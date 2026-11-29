import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_52180
def fromWords64 (words : List Nat) : Nat :=
  words.foldl (fun acc w => (acc <<< 64) ||| w) 0

variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S
lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
    ∀ {S'}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))
lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega
lemma Live.steps {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Steps m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.widen ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (ih.widen ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Steps.liveCount {m T q u S} (h : Steps m T q u S) :
    ∃ k t, ∃ S0 : Finset ℕ, k ≤ q ∧ t ≤ u ∧ u + k ≤ q + t ∧
      (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done S h => exact ⟨0, 0, {T}, le_rfl, le_rfl, le_rfl, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k+1, t+1, insert a (S1.erase (a ^^^ m)), by omega, by omega, by omega, ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx; simp at hx; rcases hx with rfl | ⟨h1,h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
      refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1,h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
def NoShort (m T k t : ℕ) (A : Set ℕ) : Prop :=
  ∀ q u, u ≤ t → q + t < k + u + (if u < t then 1 else 0) → ¬ Steps m T q u A
lemma NoShort.mono {m T k t : ℕ} {A B : Set ℕ} (h : NoShort m T k t B) (hAB : A ⊆ B) : NoShort m T k t A :=
  fun q u hu hq st => h q u hu hq (st.widen hAB)
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ NoShort m T k t (C m S)
lemma Un.steps {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Steps m T q u (C m S')) :
    Steps m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.widen ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.steps {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Steps m T q u (C m S')) :
    Steps m T (q + 1) u (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (hs.widen ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) (t + 1) (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q u hu hq hs => hm (q + 1) (u + 1) (by omega) (by split_ifs at hq ⊢ <;> omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) t (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q u hu hq hs => hm (q + 1) u hu (by split_ifs at hq ⊢ <;> omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k t (by omega) (by simp; omega)
  refine hl.steps.widen fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : NoShort m T (k + 1) t (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k t le_rfl (by simp)
  refine hl.steps.widen fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → t = t2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk ht2
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (t2 + 1) (by omega) (by split_ifs <;> omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.steps.widen fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk, ← ht2]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (t0 + 2) (by omega) (by split_ifs <;> omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.steps.widen fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
end proj
section countProjection
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) (u+1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.stepKill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)

lemma Min.projectCount (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q u, u ≤ t ∧ q + (S.filter (Cst n)).card + t ≤ k + u ∧ Steps n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, le_rfl, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
        rw [ite_eq_right hcb]; omega
end countProjection
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, u, hu, hq, hs⟩ := h.projectCount (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q u hu (by split_ifs <;> omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : NoShort m T (k + 1) t (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : NoShort m T (k + 1) (t + 1) (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : NoShort m T k 0 (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl hm
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih (by simpa using hc') rfl hmin.2 ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NoShort m T k t (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 1270
def AA : Nat := (fromWords64 [0x1ffffbfffffdff,0xffbfffffdfffffef,0xfffdfffffdfffffd,0xfffffdffffbfffff,0xbfffff7fffff7fff,0xefffffefffffdfff,0xffdffffbfffffbff,0xff7fffeffffd7fff,0xfeafffffd57ffffe,0xabfffff55fffffaf,0xffffdfffffaaffff,0xfd5bfffff5afffff,0xd6d7ffffefffffd6,0xd6aafffffd5bffff,0xf6fffffdad5b5fff,0xffbfffff6dbfffff,0,0,0,0])
def HX : Nat := (fromWords64 [163840,0x15000002a800001,0x5400000aa0000050,0x200000550000,0x2a400000a500000,0x2928000010000029,0x2955000002a40000,0x900000252a4a000,0x40000092400000,0,0,0,0])
def HY : Nat := (fromWords64 [0x20000400000200,0x40000020000010,0x2000002000002,0x20000400000,0x4000008000008000,0x1000001000002000,0x20000400000400,0x80001000000000,0,0,0,0,0,0,0,0,0,0,0,0])
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := f n
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def pos (t : Nat) : Bool := match t with | 0 => false | _+1 => true
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def midO (f : Nat → Nat → List W → Bool) (κ m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (mid (f s) m g e n z v a c da dc s x y) (Nat.ble κ s))
def nodeO (f : Nat → Nat → List W → Bool) (κ : Nat) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (midO f κ m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := match t with | 0 => false | n+1 => h n
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(255, 278), (278, 281), (281, 284), (284, 287), (287, 310), (310, 333), (333, 335), (335, 338), (338, 341), (341, 343), (343, 345), (345, 348), (348, 350), (350, 353), (353, 376), (376, 379), (379, 402), (402, 405), (405, 407), (407, 409), (409, 432), (432, 434), (434, 436), (436, 438), (438, 440), (440, 443), (443, 445), (445, 448), (448, 451), (451, 453), (453, 476), (476, 499), (499, 501), (501, 504), (504, 507), (507, 509), (509, 532), (532, 534), (534, 537), (537, 539), (539, 562), (562, 565), (565, 567), (567, 569), (569, 592), (592, 594), (594, 596), (596, 598), (598, 621), (621, 644), (644, 646), (646, 669), (669, 671), (671, 673), (673, 675), (675, 698), (698, 700), (700, 702), (702, 704), (704, 727), (727, 729), (729, 731), (731, 733), (733, 756), (756, 758), (758, 760), (760, 783), (783, 785)]
def segsY : List (ℕ × ℕ) := [(785, 804), (804, 823), (823, 842), (842, 866), (866, 885), (885, 909), (909, 932), (932, 956), (956, 975), (975, 999), (999, 1022), (1022, 1046), (1046, 1065), (1065, 1089), (1089, 1113), (1113, 1137), (1137, 1156), (1156, 1181), (1181, 1206), (1206, 1225), (1225, 1250), (1250, 1269)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : L_meta_52180.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
inductive LiveG (R : ℕ → ℕ) (m T κ : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : LiveG R m T κ 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : LiveG R m T κ k t (insert (a ^^^ m) U) →
      LiveG R m T κ (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → (R a ≠ 0 → R b ≠ 0 → κ ≤ op d a b) →
      LiveG R m T κ k t (insert (op d a b) U) → LiveG R m T κ (k + 1) t (insert a (insert b U))
lemma LiveG.live {m T κ k t : ℕ} {S : Finset ℕ} (h : LiveG R m T κ k t S) : Live Z0 m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (al0 _ _ _) ih
lemma LiveG.mono {m T κ κ' k t : ℕ} {S : Finset ℕ} (hk : κ ≤ κ') (h : LiveG R m T κ' k t S) : LiveG R m T κ k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hg _ ih => exact .bi hab (fun h1 h2 => hk.trans (hg h1 h2)) ih
lemma Live.toG (hR : RR R) {m T κ k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LiveG R m T κ k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | @bi k t d a b U hab hal _ ih => exact .bi hab (fun h1 h2 => absurd hal (hR d a b h1 h2)) ih
lemma Live.toG0 {m T k t : ℕ} {S : Finset ℕ} (h : Live Z0 m T k t S) : LiveG R m T 0 k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab _ _ ih => exact .bi hab (fun _ _ => Nat.zero_le _) ih
lemma front_min {m T κ : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) (hRR : RR R) {k t : ℕ} {S : Finset ℕ} (hl : LiveG R m T κ k t S)
    (hm : NoShort m T k t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ κ ≤ op d a b ∧ Bi Z0 d a b S S1 ∧ LiveG R m T (op d a b) k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k t (by omega) (by simp; omega)
      refine hl.live.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hs
      refine hm (q + 1) (u + 1) (by omega) (by split_ifs at hq ⊢ <;> omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hκ, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy, hκ,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hg hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, al0 _ _ _⟩
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg'
      apply hm k t le_rfl (by simp)
      refine hl.live.steps.widen fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg'
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : NoShort m T k t (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q u hu hq hs
      refine hm (q + 1) u hu (by split_ifs at hq ⊢ <;> omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, hκ, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hg hW.1 hW.2, hb0, h.toG hRR⟩
      · have hal : Al R d0 a b := hR _ _ _ (by
          by_contra hc; push Not at hc; exact hW hc)
        exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      have eq1 : insert a (insert b U) = insert x (insert y (insert a (insert b (V.erase o)))) := by
        rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      have eq2 : insert a (insert b (insert (op d x y) (V.erase o))) = insert (op d x y) (insert a (insert b (V.erase o))) := by
        ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      have eq3 : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
        rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
      by_cases hW : R a ≠ 0 ∧ R b ≠ 0
      · rcases Nat.lt_or_ge (op d x y) o with hlt | hle
        · refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hκ,
            ⟨hxy, insert a (insert b (V.erase o)), eq1, eq2, hal'⟩, ?_⟩
          refine .bi (d := d0) (a := a) (b := b) hab (fun _ _ => hlt.le) ?_
          rw [eq3]; exact hl1
        · refine Or.inr ⟨k0 + 1, d0, a, b, insert o U, rfl, hW.1, hW.2, hg hW.1 hW.2, hb0, ?_⟩
          rw [e1]; exact .bi hxy (fun _ _ => hle) (hl1.mono hle)
      · refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy, hκ,
          ⟨hxy, insert a (insert b (V.erase o)), eq1, eq2, hal'⟩, ?_⟩
        refine .bi (d := d0) (a := a) (b := b) hab (fun h1 h2 => (hW ⟨h1, h2⟩).elim) ?_
        rw [eq3]; exact hl1
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
lemma node_eqO (f : ℕ → ℕ → List W → Bool) (κ : ℕ) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO f κ d l m g e n z v go = go (pair (modeF n e (midO f κ m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_eq_of {n e : ℕ} {h1 h2 : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc s x y : ℕ}
    (h : h1 a c da dc s x y = h2 a c da dc s x y) : modeF n e h1 a c da dc s x y = modeF n e h2 a c da dc s x y := by
  unfold modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> simp [f0, f1, f2, h]
lemma midO_eq {f : ℕ → ℕ → List W → Bool} {κ m g e n z : ℕ} {v : List W} {a c : W} {da dc s x y : ℕ} (hκ : κ ≤ s) :
    midO f κ m g e n z v a c da dc s x y = mid (f s) m g e n z v a c da dc s x y := by
  unfold midO; rw [Nat.ble_eq_true_of_le hκ]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
end sound
def rawP : List ℕ := [(fromWords64 [524287,0xf800000000000000,0,0,0x3fffff8000007,0xfffff00000fffffe,0x1ffff8000001,0x5508200aa00100,0x55000802a9104015,0x48200aa040154082,0xaa000802a80020,0xaa414100550200a,0xa000808200aa4608,0x2a98200aa001050,0x401540802a892080,0x2a80000000000000,0,0,0,0x421804050c04,0x21804110c830ea60,0x210c02082c02082c,0x2082c0421804103,0x8041070082070108,0x609152e01040c122,0xa5c042181452b808,0x43010860210c0000,(2^53),0x440000020,0x1fffff820000,0,0x10d000000fffffc0,0x602000001180000,0x600000021434000,0x3fffff6dbfffff,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa]), (fromWords64 [4095,0xffe000001fffffc0,0x3fffffbfffff0,0xfffffe,0xffffc00000000000,0x5660000acc00005,0x6622002b31400159,0x8800acc001598000,0xacc00002b310800,0xacc48400566000ac,0xc00022000acc5000,0x2b30800acc211210,0x1598002b3186002,0xb300000000000000,0,0,0,0x8460080a3008,0x4600822300410380,0x42300410d00410d0,0x410d00846048a9d,0x821809153a0211,0x80a19740a1970041,0xa0084601863d010,0x8c02118042300000,0,0x880000050000002f,0xffffc00000000000,69206016,0x1617ffffe0000000,0x1088000001400000,0x6fffffd8c585fff,0xff80000061800000,0xcccccccccccccccc,0xcccccccccccccccc,0xcccccccccccccccc,0xcccccccccccccccc]), (fromWords64 [0xffffff,0,0x7fffff0000,0x7fffff00000fff,0xffefffffc0000000,0x3fffffbfffff7,0xfffff7fffe000000,72,0x5678010acf044856,0x782842b3c152159e,0x10acf02159e0210,0xacf04642b3c1610a,0xcf05b08567810acf,0x4102810acf05242,0xb3c010acf06816c2,0x159e042b3c1b042b,0x3c00000000000000,0,0,0,0x1008212ac4010,0x801004400800c00,0x8040488560080100,0x48856010080508a9,0x508a20200400402,0xc11a40c11a0182,0x3481008020040020,0x1004020080410000,285212672,0xa00000055fffff80,524288,0x118000005800000,0x16c0000000000010,0xc0a00000015bffff,0xf0000001a05b0000,0x6c000000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0]), (fromWords64 [0x7fffff7fff,0xff00000000000fff,0xffefffffdfffffdf,0xfff8000000000000,0,0,0x6780000cf0050067,0x802a033c000019e0,0xcf00019e00000,0xcf0050033c01280c,0xf000000678000cf0,0x4802a00cf000003,0x3c0000cf006b4000,0x19e00033c0124033,0xc000000000000000,0,0,0,0x2090820308420,0x9082048841023021,0x48450a66450a664,0x1022042090860cc9,0x860cc30c19930824,0x2102206102204204,0x40c2090840881841,0x2108242104840000,335544320,0xabfffff000000000,0,0x140000005afffff,0xc000000000000016,0xaafffffc000000,7197425664,0x6dbfffff,0xff00ff00ff00ff00,0xff00ff00ff00ff00,0xff00ff00ff00ff00,0xff00ff00ff00ff00]), (fromWords64 [0xffffff00000,0x7fffff7fff,0xff7fffff7fffe000,0,0,0,2,0x7800204f00054278,0x13c000009e00,0x4f00009e000804,0xf0005213c000004f,0x2780004f00,0x5b50004f0000013,0xc00004f0004a4480,0x9e00013c0000013c,0,0,0,0,0x4103040c01841,0x31428f1820440c2,0x81860c47860c478,0x60c478410308100e,0x8100c10201c1040,0xc204038204038408,0x70410308100e082,0x61040c208180000,0x800000157ffffe,0,(2^21),0x15bfffff0000000,22,0xd600000000000000,7203414015,0xffbfffff00000000,0xffff0000ffff0000,0xffff0000ffff0000,0xffff0000ffff0000,0xffff0000ffff0000]), (fromWords64 [0xffffff7ffff,0xfbffff0000000000,0,0,0,0,3,0x8000287000000380,0x1c000000e000,0x700000e0000887,0x1c00000070,0x3800007000,0x12580870000041c,0x1070000000000,0xe00001c0000001c0,0,0,0,0,0x821c08300e082,0x1c1830fe0c187f04,0x10e0810780810780,0x810780821c1020f0,0x1020f02041e02087,0x4083c04083c0810,0x780821c1020f0104,0x3820870410e00000,0xafffffc0000000,0,2818047,0xfc00000000000000,22,0xd6aafffffd5bffff,0xf6fffffc00000000,0,0xffffffff00000000,0xffffffff00000000,0xffffffff00000000,0xffffffff00000000]), (fromWords64 [0xffffff,0x7fffe00000000000,0,0,0,0,0,76,0x18000000c00,0x600000030000,0x180000300000218,0x46000004180,0x120c000018000,0x1800000060,0x180000000003,0x60000000600,0,0,0,0,0x103e0303ff0103,0xe0203f00101f8008,0x1f0101f80101f801,0x1f80103e0203f00,0x203f00407e0040f8,0x80fc0080fc0101f,0x80103e0203f00207,0xc040f8081f017fff,0xfe00000000000000,0,2818047,0xfd5bfffff5afffff,0xd6d7ffffefffffc0,0,0,0,0xffffffffffffffff,0,0xffffffffffffffff,0]), (fromWords64 [0x7fffe000000,0,0,0,0,0,0,16,0x20000001000,0x800000040000,0x200000400000020,0x8000000200,0x10000020000,0x2000000080,0x200000000004,0x80000000800,0,0,0,0,0x1fc003fc0001fc,0x3fc0001fe0000f,0xe001fe0001fe0001,0xfe0001fc003fc000,0x3fc0007f80007f00,0xff0000ff0001fe0,0x1fc003fc0003f8,0x7f000fe0017fff,0xfeafffffd57ffffe,0xabfffff55fffffaf,0xffffdfffff800000,0,0,0,0,0,0xffffffffffffffff,0xffffffffffffffff,0,0])]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 256 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := (fromWords64 [0x1ffffbfffffdff,0xffbfffffdfffffef,0xfffdfffffdfffffd,0xfffffdffffbfffff,0xbfffff7fffff7fff,0xefffffefffffdfff,0xffdffffbfffffbff,0xff7fffeffffd7fff,0xfeafffffd57ffffe,0xabfffff55fffffaf,0xffffdfffffaaffff,0xfd5bfffff5afffff,0xd6d7ffffefffffd6,0xd6aafffffd5bffff,0xf6fffffdad5b5fff,0xffbfffff6dbfffff,0xffffffffffffffff,0xfffffffffffffffe,0xffffffffffffffee,0xfffefffceeeeaa00])
def kz (Z : ℕ) : ℕ := (List.range 8).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 97
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
def FF : ℕ := 2 ^ MM - 1
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t κ z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (fun s => ih (Nat.sub k 1) t s) κ (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q,u,hu,hq,hs⟩ := hm.projectCount p1 p2 p3
  have hqb : ¬ q + b j + t < k + u := fun h => hc j hj q u hu h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound2 {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
  gate_sound2 X hs hm hk hd hn hSe hb hl ha hc (pair_false hp d')
lemma gate_soundO {f : ℕ → ℕ → List W → Bool} {κ : ℕ} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hκ : κ ≤ (opW d' a c).s)
    (hp : pair (modeF n e (midO f κ m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f (opW d' a c).s z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
  gate_sound2 X hs hm hk hd hn hSe hb hl ha hc ((modeF_eq_of (midO_eq hκ)).symm.trans (pair_false hp d'))
lemma node_biO {f : ℕ → ℕ → List W → Bool} {κ : ℕ} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_52180.X → L_meta_52180.X → Bool) → List L_meta_52180.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hκ : κ ≤ op d' x y)
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : nodeO f κ d l m g e n z v go = false) : ∃ z' r, f (op d' x y) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eqO] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb hl ha hc (by rw [opW_s]; exact hκ) h
    exact ⟨z', r, by rw [opW_s] at h1; exact h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_soundO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [opW_s, op_comm]; exact hκ) h
    exact ⟨z', r, by rw [opW_s, op_comm] at h1; exact h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := b
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    by_cases hkill : a.c.testBit (5*j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    rw [pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_52180.X → L_meta_52180.X → Bool) → List L_meta_52180.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_52180.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_soundO (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t κ z : ℕ) (v : List W) (S : Finset ℕ), f k t κ z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveG R m T κ k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False)
    {k t κ z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveG R m T κ k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_52180.X → L_meta_52180.X → Bool) → List L_meta_52180.X → Bool,
      nodeO (fun s => f (k - 1) t s) κ (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.live, hmW.mono (C_mono Set.subset_union_right)⟩
  have hcard := hs.rep.card
  rcases front_min hR2 hR hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hκ, hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_biO X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.live hy) hb hl1.live hκ (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 t le_rfl (by simp) (hl1.live.steps.widen fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q u hu hq hs'
      refine hmW (q + 1) u hu (by split_ifs at hq ⊢ <;> omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem look1_soundO (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t κ z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t κ z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveG R m T κ k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t κ z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t κ z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (fun s => look1 l m g K fuel (k - 1) t s) κ (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.live, hmW.mono (C_mono Set.subset_union_right)⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_soundO X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52180.X.s e))
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO (fun s => look1 l m g K K (Nat.sub k 1) t s) 0 (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO (fun s => look1 l m g K K (k - 1) t s) 0 (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO (fun s => look1 l m g K K (k - 1) t s) 0 (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, hmW.mono (C_mono Set.subset_union_right)⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_soundO X hR hR2 (K := K) (f := look1 l m g K K) (look1_soundO X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl.toG0 hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_52180.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52180.X.s e)) hpb
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimumNoShort {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 16 + t) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : NoShort (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, lower.mono (C_mono hSW)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
    change 3 = RZ [] Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
  intro q u hu hq hs
  rw [RZ_set] at hs
  refine lower q u hu hq (hs.widen ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
end BinarySearch

def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))

lemma HasGrade.mono {t z g1 g2 : ℕ} (h : HasGrade t (z, g2)) (hle : g1 ≤ g2) : HasGrade t (z, g1) :=
  fun q u hu hq st => h q u hu (by omega) st

namespace BinarySearch
noncomputable section
end

noncomputable section
end
end BinarySearch

def coversGrade (T : List (ℕ × ℕ)) (z g : ℕ) : Bool :=
  T.any (fun e => Nat.beq e.1 z && Nat.ble g e.2)
lemma hasGrade_of_covers {t z g : ℕ} {T : List (ℕ × ℕ)} (hT : ∀ e ∈ T, HasGrade t e)
    (hc : coversGrade T z g = true) : HasGrade t (z, g) := by
  simp only [coversGrade, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨⟨z', g'⟩, hm, rfl, hle⟩ := hc
  exact (hT _ hm).mono hle

def projectedInput (z i : Nat) := rawP.getD i 0 &&& mz z
def word0 : Nat := (fromWords64 [0x421084210842108,0x4210842108421084,0x2108421084210842,0x1084210842108421,0x842108421084210])
def word1 : Nat := (lz 4)
def word2 : Nat := (mz 4)
def word3 : Nat := (fromWords64 [0x42108400000000,0x84210842108,0x4000000000000080,0x21084200000,(2^25)])
def word4 : Nat := (fromWords64 [0x400004000,0x8021000010002008,0x4000802100421000,0x400000200002,0x4010800000001])
def word5 : Nat := (fromWords64 [0x42108421084210,0x8421000000000000,132,0x2108400000000000,(2^30)])
def word6 : Nat := (fromWords64 [0x40000021084000,0x84210000000,0x210842100000004,0x20000010842,(2^20)])
def word7 : Nat := (fromWords64 [0x2000020000210,0x8000080000842000,0x210800008420000,0x2000001000010000,0x1084000000008000])
def word8 : Nat := (fromWords64 [0x100001000200,0x420004000800108,0x200042008401000,0x100000080000800,0x1000210000000400])
def word9 : Nat := (fromWords64 [0x8000080010,0x401000200040100,0x4010040108021000,0x8000004000040,0x80200800000020])
def word10 : Nat := (fromWords64 [0x5ad6ad6b5a52b4a,0x5293ad694ad294a4,0xeb2a4a53a4a33a52,0x949ce94a4e739ca5,0x394a528c63294a31])
def word11 : Nat := (projectedInput 4 1)
def word12 : Nat := (projectedInput 4 6)
def word13 : Nat := (2^44)
def word14 : Nat := (projectedInput 4 0)
def word15 : Nat := (projectedInput 4 3)
def word16 : Nat := (projectedInput 4 5)
def word17 : Nat := (projectedInput 4 7)
def word18 : Nat := (projectedInput 4 4)
def word19 : Nat := (2^59)
def word20 : Nat := (fromWords64 [70936231936,(2^25)])
def word21 : Nat := (fromWords64 [68719478850,0x1000000000100000])
def word22 : Nat := (fromWords64 [0x80000800,0x84200000008000])
def word23 : Nat := (fromWords64 [67108928,0x80010800000400])
def word24 : Nat := (fromWords64 [2097154,0x4010040000020])
def word25 : Nat := (fromWords64 [65536,0x1000200840000001])
def word26 : Nat := ((projectedInput 4 6) ||| (projectedInput 4 7))
def word27 : Nat := (fromWords64 [0x56d6ada949d2b4a,0xd2b4a5274ad2b4ad,0x291a4653a4e54a4e,0x949d274a4e929465,0x394e539463194a32])
def word28 : Nat := ((projectedInput 4 3) ||| (projectedInput 4 6))
def word29 : Nat := (fromWords64 [0x56b4ad6b4a5295a,0x5295a4e949d2939d,0x293a4a54a4a749ce,0x93a4e7394e7394a5,0x29ca529c6118c631])
def word30 : Nat := ((projectedInput 4 1) ||| (projectedInput 4 5))
def word31 : Nat := (2^50)
def word32 : Nat := ((projectedInput 4 0) ||| (projectedInput 4 1))
def word33 : Nat := (fromWords64 [0x5294a5294a5294a,0x5294a5294a5294a5,0x2b3ace75ace7594e,0x739ce739ce739ce7,0x39ce739c21294a52])
def word34 : Nat := (fromWords64 [8300517311,0xf7ffef5ffe9fffaf])
def word35 : Nat := (fromWords64 [0x10842108421,0x842108421084210])
def word36 : Nat := (2^48)
def word37 : Nat := ((projectedInput 4 3) ||| (projectedInput 4 7))
def word38 : Nat := ((projectedInput 4 4) ||| (projectedInput 4 6))
def word39 : Nat := ((projectedInput 4 4) ||| (projectedInput 4 7))
def word40 : Nat := ((projectedInput 4 5) ||| (projectedInput 4 6))
def word41 : Nat := ((projectedInput 4 5) ||| (projectedInput 4 7))
def word42 : Nat := ((projectedInput 4 0) ||| (projectedInput 4 6))
def word43 : Nat := ((projectedInput 4 0) ||| (projectedInput 4 7))
def word44 : Nat := ((projectedInput 4 1) ||| (projectedInput 4 6))
def word45 : Nat := ((projectedInput 4 1) ||| (projectedInput 4 7))
def word46 : Nat := 0x2800000000000000
def word47 : Nat := (fromWords64 [2112,0])
def word48 : Nat := (fromWords64 [20971520,0])
def word49 : Nat := ((projectedInput 4 0) ^^^ mz 4)
def word50 : Nat := (fromWords64 [0x6739ce718c6318c,0x6318c6318c6318c6,0x316c5ad8c5ad8b5a,0xd6b5ad6b5ad5ad6b,0x5ad6b5aca539ce73])
def word51 : Nat := ((projectedInput 4 1) &&& (projectedInput 4 5))
def word52 : Nat := (2^63)
def word53 : Nat := (fromWords64 [0x6339c66f7bdf17c,0x5f17bdef7c5f17c5,0xef5bd6b7bdab7b56,0xd6adab6b56d4a529,0x5a5695a4a529ce53])
def word54 : Nat := ((projectedInput 4 0) ||| (projectedInput 4 3))
def word55 : Nat := ((projectedInput 4 1) ||| (projectedInput 4 4))
def word56 : Nat := ((projectedInput 4 3) ||| (projectedInput 4 5))
def word57 : Nat := ((projectedInput 4 0) ||| (projectedInput 4 4))
def word58 : Nat := (fromWords64 [(2^48),0x4000000100021000,0,(2^35)])
def word59 : Nat := (fromWords64 [524288,(2^33),0x10040100000000,64,0])
def word60 : Nat := (fromWords64 [(2^44),0x4000800108,0,(2^31),0])
def word61 : Nat := (fromWords64 [0x42108400000000,0,128,0,0])
def word62 : Nat := (fromWords64 [40960,0])
def word63 : Nat := (fromWords64 [0x50000000,0])
def word64 : Nat := (fromWords64 [7226742719,0xd7ffaf57fe9fffaf])
def word65 : Nat := ((projectedInput 5 3) ||| (projectedInput 5 6))
def word66 : Nat := ((projectedInput 6 3) ||| (projectedInput 6 6))
def word67 : Nat := ((projectedInput 20 3) ||| (projectedInput 20 6))
def word68 : Nat := ((projectedInput 36 3) ||| (projectedInput 36 6))
def word69 : Nat := ((projectedInput 21 3) ||| (projectedInput 21 6))
def word70 : Nat := ((projectedInput 37 3) ||| (projectedInput 37 6))
def word71 : Nat := ((projectedInput 38 3) ||| (projectedInput 38 6))
def word72 : Nat := ((projectedInput 133 3) ||| (projectedInput 133 6))
def word73 : Nat := ((projectedInput 164 3) ||| (projectedInput 164 6))
def word74 : Nat := ((projectedInput 39 3) ||| (projectedInput 39 6))
def word75 : Nat := ((projectedInput 53 3) ||| (projectedInput 53 6))
def word76 : Nat := ((projectedInput 149 3) ||| (projectedInput 149 6))
def word77 : Nat := ((projectedInput 165 3) ||| (projectedInput 165 6))
def word78 : Nat := ((projectedInput 166 3) ||| (projectedInput 166 6))
def word79 : Nat := (fromWords64 [0x56b4ad6b4ad695a,0xd295a4e949d2939d,0x293aca55a4a749d2,0x93a527394e7394e7,0x29ce529c61294652])
def word80 : Nat := (fromWords64 [5301598111,0x7ffbe7dfdfb7dfff])
def word81 : Nat := (((projectedInput 182 0) &&& (projectedInput 182 3)) &&& (projectedInput 182 6))
def word82 : Nat := (fromWords64 [0xfff7bdde,0xfff7f7bbddfef7fb])
def word83 : Nat := ((projectedInput 4 0) &&& (projectedInput 4 1))
def word84 : Nat := (fromWords64 [0x8400084010,0x8421000210042108,0x4010842108421000,0x8400004200042,0x84210800000021])
def word85 : Nat := (fromWords64 [0x40008021084010,0x401084210040100,0x4210842108021004,0x8020004010842,0x80200800100020])
def word86 : Nat := ((projectedInput 4 3) &&& (projectedInput 4 6))
def word87 : Nat := (fromWords64 [0x42108401000200,0x420084210842108,0x4200042008401080,0x100021084200800,0x1000210002000400])
def word88 : Nat := ((projectedInput 4 6) &&& (projectedInput 4 7))
def word89 : Nat := (fromWords64 [0x42108421084210,0x8421084210842108,0x4000000000000084,0x2108421084200000,0x42000000])
def word90 : Nat := ((projectedInput 4 0) ||| (projectedInput 4 5))
def word91 : Nat := ((projectedInput 4 1) ||| (projectedInput 4 3))
def word92 : Nat := ((projectedInput 4 3) ||| (projectedInput 4 4))
def word93 : Nat := ((projectedInput 4 4) ||| (projectedInput 4 5))
def word94 : Nat := (fromWords64 [7226771391,0xd7fbef5ffe9fefaf])
def word95 : Nat := (((projectedInput 4 0) ||| (projectedInput 4 1)) ||| (projectedInput 4 5))
def word96 : Nat := (fromWords64 [8300517309,0xf7faef5efe9dffaf])
def word97 : Nat := (fromWords64 [8300517311,0x77feaf5fbe9f7faf])
def word98 : Nat := (fromWords64 [0x15ad695a529,0x4acab29d27294a32])
def word99 : Nat := (fromWords64 [0x15ad695a529,0x49cab49d27294a32])
def word100 : Nat := (fromWords64 [0x15ad2b5a529,0x4a4eb494e7294652])
def word101 : Nat := (fromWords64 [0x15ad2b5a529,0x4a4eb29567294652])
def word102 : Nat := (((projectedInput 4 3) ||| (projectedInput 4 6)) ||| (projectedInput 4 7))
def word103 : Nat := (fromWords64 [8233408447,0xf7efef57fe97ffaf])
def word104 : Nat := (fromWords64 [8299468695,0xf7f7ef4ffc9fffaf])

lemma gradeStepAny {z g t : ℕ} {Q : List (ℕ × ℕ)} 
    (hp : pOk z Q = true) (hlim : g ≤ 16) (hg1 : 1 ≤ g)
    (hprev : 0 < t → HasGrade (t - 1) (z, g)) (hcur : HasGrade t (z, g - 1))
    (hQ : ∀ e ∈ Q, HasGrade t e)
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, BinarySearch.chk [] Q z (g - 1 + t) t p.1 p.2 = false) : HasGrade t (z, g) := by
  have pn := hp
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at pn
  obtain ⟨⟨p0, p1⟩, _⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  intro q u hu hq st
  by_cases hut : u < t
  · exact hprev (by omega) q u (by omega) hq st
  · have hue : u = t := by omega
    subst u
    by_cases hql : q < g - 1 + t
    · exact hcur q t le_rfl hql st
    · have hqe : q = g - 1 + t := by omega
      subst q
      obtain ⟨k, v, S, hk, hv, hkv, hS, hl⟩ := st.liveCount
      by_cases hvt : v < t
      · exact hprev (by omega) k v (by omega) (by omega) (hl.steps.widen hS)
      · have hve : v = t := by omega
        subst v
        by_cases hkl : k < g - 1 + t
        · exact hcur k t le_rfl hkl (hl.steps.widen hS)
        · have hke : k = g - 1 + t := by omega
          subst k
          have hns : NoShort (mz z) (tz z) (g - 1 + t) t (C (mz z) (WZ [] z)) := by
            intro q' u' hu' hq' st'
            by_cases hlt : u' < t
            · rw [if_pos hlt] at hq'; exact hprev (by omega) q' u' (by omega) (by omega) st'
            · rw [if_neg hlt] at hq'; exact hcur q' t le_rfl (by omega) (by rwa [show u' = t by omega] at st')
          have hCS : C (mz z) (S : Set ℕ) ⊆ C (mz z) (WZ [] z) := by
            rintro x (hx | hx); exact hS hx; exact Or.inr hx
          have hm : Min Z0 (mz z) (tz z) (g - 1 + t) t S := ⟨hl, hns.mono hCS⟩
          have hbd : ∀ x ∈ S, x &&& mz z = x := by
            intro x hx
            rcases hS hx with ⟨w, _, rfl⟩ | c
            · rw [Nat.and_assoc, Nat.and_self]
            · simp at c; rcases c with rfl | rfl <;> simp
          obtain ⟨ha, hb⟩ := hm.proper (by simp only [tz, nl, Nat.and_assoc, Nat.and_self]) (nb p0) (nb p1) hbd
          have hSW : (S : Set ℕ) ⊆ WZ [] z := by
            intro x hx
            rcases hS hx with h | c
            · exact h
            · simp at c; rcases c with rfl | rfl
              · exact absurd hx ha
              · exact absurd hx hb
          refine BinarySearch.rejectMinimumNoShort (Q := Q) (L := g + t) hp (by omega) (by omega) hQ hSW hl hns M hMf ?_
          intro p hpM
          simpa [show g + t - 1 = g - 1 + t by omega] using hchk p hpM

lemma lowerNegBudget {e : Nat × Nat} (h : HasGrade 1 e) : HasGrade 0 e :=
  fun q u hu hq st => h q u (by omega) hq st

noncomputable def bandTest (before : List (Nat × Nat)) (z h t : Nat) : Bool :=
  pOk z (pr before z) && (List.range h).all (fun i => !BinarySearch.chk [] (pr before z) z (i+t) t FF 1)

lemma certifiedBand (before : List (Nat × Nat)) (z h t : Nat) (ht : t ≤ 1) (cap : h ≤ 16)
    (prior : ∀ e ∈ before, HasGrade t e)
    (mono : 0 < t → HasGrade 0 (z,h))
    (tested : bandTest before z h t = true) : HasGrade t (z,h) := by
  simp only [bandTest,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at tested
  have band : ∀ i ≤ h, HasGrade t (z,i) := by
    intro i hi
    induction i with
    | zero =>
      intro q u hu hq st
      have cnt := st.signCount
      change q < 0 + u at hq
      omega
    | succ i ih =>
      apply gradeStepAny (Q := pr before z) (M := [(FF,1)]) tested.1 (by omega) (by omega)
      · intro pos
        have eq : t = 1 := by omega
        subst t
        exact (mono pos).mono hi
      · exact ih (by omega)
      · intro e he
        exact prior e (List.mem_of_mem_filter he)
      · decide +kernel
      · intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact tested.2 i (by omega)
  exact band h le_rfl

namespace RangeBounds
def grades5 : List (Nat × Nat) := []
lemma grades5_ok : ∀ e ∈ grades5, HasGrade 1 e := by simp [grades5]
def floors5 : List (Nat × Nat) := []
lemma floors5_ok : ∀ e ∈ floors5, HasGrade 0 e := by simp [floors5]
def floors4Rows : List (Nat × Nat) := [(15, 5), (23, 7), (29, 7), (30, 5), (39, 5), (45, 7), (46, 7), (53, 5), (54, 7), (60, 5), (71, 5), (77, 5), (78, 5), (85, 5), (86, 5), (92, 5), (101, 5), (102, 5), (108, 5), (116, 5), (135, 5), (141, 5), (142, 5), (149, 5), (150, 5), (156, 5), (165, 5), (166, 5), (172, 5), (180, 5), (197, 4), (198, 4), (204, 4), (212, 4), (228, 4)]
def floors4 := floors4Rows ++ floors5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floors4Checks : ∀ e ∈ floors4Rows, bandTest grades5 e.1 e.2 0 = true := by
  intro e he
  simp only [floors4Rows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floors4_ok : ∀ e ∈ floors4, HasGrade 0 e := by
  rintro ⟨z,h⟩ mem
  obtain he | he := List.mem_append.mp mem
  · have limits : (floors4Rows.all (fun e => decide (e.2 ≤ 16))) = true := by decide +kernel
    apply certifiedBand grades5 z h 0 (by decide) (of_decide_eq_true (List.all_eq_true.mp limits _ he))
    · exact fun e h => lowerNegBudget (grades5_ok e h)
    · omega
    · exact floors4Checks (z,h) he
  · exact floors5_ok (z,h) he
def grades4Rows : List (Nat × Nat) := [(15, 5), (23, 7), (29, 7), (30, 5), (39, 5), (45, 7), (46, 7), (53, 5), (54, 7), (60, 5), (71, 5), (77, 5), (78, 5), (85, 5), (86, 5), (92, 5), (101, 5), (102, 5), (108, 5), (116, 5), (135, 5), (141, 5), (142, 5), (149, 5), (150, 5), (156, 5), (165, 5), (166, 5), (172, 5), (180, 5), (197, 4), (198, 4), (204, 4), (212, 4), (228, 4)]
def grades4 := grades4Rows ++ grades5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma grades4Checks : ∀ e ∈ grades4Rows, bandTest grades5 e.1 e.2 1 = true := by
  intro e he
  simp only [grades4Rows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma grades4_ok : ∀ e ∈ grades4, HasGrade 1 e := by
  rintro ⟨z,h⟩ mem
  obtain he | he := List.mem_append.mp mem
  · have limits : (grades4Rows.all (fun e => decide (e.2 ≤ 16))) = true := by decide +kernel
    apply certifiedBand grades5 z h 1 (by decide) (of_decide_eq_true (List.all_eq_true.mp limits _ he))
    · exact grades5_ok
    · intro _
      have covered : grades4Rows.all (fun e => coversGrade floors4 e.1 e.2) = true := by decide +kernel
      exact hasGrade_of_covers floors4_ok (List.all_eq_true.mp covered _ he)
    · exact grades4Checks (z,h) he
  · exact grades5_ok (z,h) he
def floors3Rows : List (Nat × Nat) := [(7, 8), (13, 8), (14, 8), (21, 8), (22, 8), (28, 8), (37, 8), (38, 8), (44, 8), (52, 8), (69, 7), (70, 7), (76, 7), (84, 7), (100, 7), (133, 7), (134, 7), (140, 7), (148, 7), (164, 7), (196, 7)]
def floors3 := floors3Rows ++ floors4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floors3Checks : ∀ e ∈ floors3Rows, bandTest grades4 e.1 e.2 0 = true := by
  intro e he
  simp only [floors3Rows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floors3_ok : ∀ e ∈ floors3, HasGrade 0 e := by
  rintro ⟨z,h⟩ mem
  obtain he | he := List.mem_append.mp mem
  · have limits : (floors3Rows.all (fun e => decide (e.2 ≤ 16))) = true := by decide +kernel
    apply certifiedBand grades4 z h 0 (by decide) (of_decide_eq_true (List.all_eq_true.mp limits _ he))
    · exact fun e h => lowerNegBudget (grades4_ok e h)
    · omega
    · exact floors3Checks (z,h) he
  · exact floors4_ok (z,h) he
def grades3Rows : List (Nat × Nat) := [(7, 8), (13, 8), (14, 8), (21, 8), (22, 8), (28, 8), (37, 8), (38, 8), (44, 8), (52, 8), (69, 7), (70, 7), (76, 7), (84, 7), (100, 7), (133, 7), (134, 7), (140, 7), (148, 7), (164, 7), (196, 7)]
def grades3 := grades3Rows ++ grades4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma grades3Checks : ∀ e ∈ grades3Rows, bandTest grades4 e.1 e.2 1 = true := by
  intro e he
  simp only [grades3Rows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma grades3_ok : ∀ e ∈ grades3, HasGrade 1 e := by
  rintro ⟨z,h⟩ mem
  obtain he | he := List.mem_append.mp mem
  · have limits : (grades3Rows.all (fun e => decide (e.2 ≤ 16))) = true := by decide +kernel
    apply certifiedBand grades4 z h 1 (by decide) (of_decide_eq_true (List.all_eq_true.mp limits _ he))
    · exact grades4_ok
    · intro _
      have covered : grades3Rows.all (fun e => coversGrade floors3 e.1 e.2) = true := by decide +kernel
      exact hasGrade_of_covers floors3_ok (List.all_eq_true.mp covered _ he)
    · exact grades3Checks (z,h) he
  · exact grades4_ok (z,h) he
def floors2Rows : List (Nat × Nat) := [(5, 10), (6, 10), (12, 10), (20, 10), (36, 10), (68, 11), (132, 11)]
def floors2 := floors2Rows ++ floors3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floors2Checks : ∀ e ∈ floors2Rows, bandTest grades3 e.1 e.2 0 = true := by
  intro e he
  simp only [floors2Rows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma floors2_ok : ∀ e ∈ floors2, HasGrade 0 e := by
  rintro ⟨z,h⟩ mem
  obtain he | he := List.mem_append.mp mem
  · have limits : (floors2Rows.all (fun e => decide (e.2 ≤ 16))) = true := by decide +kernel
    apply certifiedBand grades3 z h 0 (by decide) (of_decide_eq_true (List.all_eq_true.mp limits _ he))
    · exact fun e h => lowerNegBudget (grades3_ok e h)
    · omega
    · exact floors2Checks (z,h) he
  · exact floors3_ok (z,h) he
def grades2Rows : List (Nat × Nat) := [(5, 10), (6, 10), (12, 10), (20, 10), (36, 10), (68, 10), (132, 10)]
def grades2 := grades2Rows ++ grades3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma grades2Checks : ∀ e ∈ grades2Rows, bandTest grades3 e.1 e.2 1 = true := by
  intro e he
  simp only [grades2Rows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma grades2_ok : ∀ e ∈ grades2, HasGrade 1 e := by
  rintro ⟨z,h⟩ mem
  obtain he | he := List.mem_append.mp mem
  · have limits : (grades2Rows.all (fun e => decide (e.2 ≤ 16))) = true := by decide +kernel
    apply certifiedBand grades3 z h 1 (by decide) (of_decide_eq_true (List.all_eq_true.mp limits _ he))
    · exact grades3_ok
    · intro _
      have covered : grades2Rows.all (fun e => coversGrade floors2 e.1 e.2) = true := by decide +kernel
      exact hasGrade_of_covers floors2_ok (List.all_eq_true.mp covered _ he)
    · exact grades2Checks (z,h) he
  · exact grades3_ok (z,h) he
end RangeBounds

abbrev grades2 := RangeBounds.grades2
lemma grades2_ok : ∀ e ∈ grades2, HasGrade 1 e := RangeBounds.grades2_ok
abbrev floors2 := RangeBounds.floors2
abbrev grades3 := RangeBounds.grades3
lemma grades3_ok : ∀ e ∈ grades3, HasGrade 1 e := RangeBounds.grades3_ok
abbrev floors3 := RangeBounds.floors3
abbrev grades4 := RangeBounds.grades4
lemma grades4_ok : ∀ e ∈ grades4, HasGrade 1 e := RangeBounds.grades4_ok
abbrev floors4 := RangeBounds.floors4
abbrev grades5 := RangeBounds.grades5
lemma grades5_ok : ∀ e ∈ grades5, HasGrade 1 e := RangeBounds.grades5_ok
abbrev floors5 := RangeBounds.floors5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B0 : BinarySearch.chk [] (pr grades2 4) 4 13 1 16 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B1 : BinarySearch.chk [] (pr grades2 4) 4 13 1 64 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B2 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^21) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B3 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^22) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B4 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^24) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B5 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^37) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B6 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^39) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B7 : BinarySearch.chk [] (pr grades2 4) 4 13 1 word13 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B8 : BinarySearch.chk [] (pr grades2 4) 4 13 1 word19 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B9 : BinarySearch.chk [] (pr grades2 4) 4 13 1 0x400000000000000000 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B10 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^75) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B11 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^77) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B12 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^86) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B13 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^88) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B14 : BinarySearch.chk [] (pr grades2 4) 4 13 1 (2^92) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1B15 : BinarySearch.chk [] (pr grades2 4) 4 13 1 word34 1 = false := by decide +kernel

def NewZ4K13T1Cases : List (ℕ × ℕ) := [(16, 0), (64, 0), (2097152, 0), (4194304, 0), (16777216, 0), (137438953472, 0), (549755813888, 0), (word13, 0), (word19, 0), ((2^70), 0), ((2^75), 0), ((2^77), 0), ((2^86), 0), ((2^88), 0), ((2^92), 0), (word34, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1Cover : mFull NewZ4K13T1Cases = true := by decide +kernel
lemma NewZ4K13T1Pass : ∀ x ∈ NewZ4K13T1Cases, BinarySearch.chk [] (pr grades2 4) 4 13 1 x.1 x.2 = false := by
  intro x hx
  simp only [NewZ4K13T1Cases,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact NewZ4K13T1B0
  · exact NewZ4K13T1B1
  · exact NewZ4K13T1B2
  · exact NewZ4K13T1B3
  · exact NewZ4K13T1B4
  · exact NewZ4K13T1B5
  · exact NewZ4K13T1B6
  · exact NewZ4K13T1B7
  · exact NewZ4K13T1B8
  · exact NewZ4K13T1B9
  · exact NewZ4K13T1B10
  · exact NewZ4K13T1B11
  · exact NewZ4K13T1B12
  · exact NewZ4K13T1B13
  · exact NewZ4K13T1B14
  · exact NewZ4K13T1B15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B0 : BinarySearch.chk [] (pr grades3 68) 68 11 1 8192 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B1 : BinarySearch.chk [] (pr grades3 68) 68 11 1 524288 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B2 : BinarySearch.chk [] (pr grades3 68) 68 11 1 (2^22) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B3 : BinarySearch.chk [] (pr grades3 68) 68 11 1 (2^29) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B4 : BinarySearch.chk [] (pr grades3 68) 68 11 1 (2^37) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B5 : BinarySearch.chk [] (pr grades3 68) 68 11 1 (2^43) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B6 : BinarySearch.chk [] (pr grades3 68) 68 11 1 word13 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B7 : BinarySearch.chk [] (pr grades3 68) 68 11 1 word31 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B8 : BinarySearch.chk [] (pr grades3 68) 68 11 1 word52 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B9 : BinarySearch.chk [] (pr grades3 68) 68 11 1 0x200000000000000000 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B10 : BinarySearch.chk [] (pr grades3 68) 68 11 1 0x400000000000000000 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B11 : BinarySearch.chk [] (pr grades3 68) 68 11 1 (2^75) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B12 : BinarySearch.chk [] (pr grades3 68) 68 11 1 (2^90) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B13 : BinarySearch.chk [] (pr grades3 68) 68 11 1 (2^94) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B14 : BinarySearch.chk [] (pr grades3 68) 68 11 1 (2^95) 0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1B15 : BinarySearch.chk [] (pr grades3 68) 68 11 1 word80 1 = false := by decide +kernel

def NewZ68K11T1Cases : List (ℕ × ℕ) := [(8192, 0), (524288, 0), (4194304, 0), (536870912, 0), (137438953472, 0), (8796093022208, 0), (word13, 0), (word31, 0), (word52, 0), ((2^69), 0), ((2^70), 0), ((2^75), 0), ((2^90), 0), ((2^94), 0), ((2^95), 0), (word80, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1Cover : mFull NewZ68K11T1Cases = true := by decide +kernel
lemma NewZ68K11T1Pass : ∀ x ∈ NewZ68K11T1Cases, BinarySearch.chk [] (pr grades3 68) 68 11 1 x.1 x.2 = false := by
  intro x hx
  simp only [NewZ68K11T1Cases,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact NewZ68K11T1B0
  · exact NewZ68K11T1B1
  · exact NewZ68K11T1B2
  · exact NewZ68K11T1B3
  · exact NewZ68K11T1B4
  · exact NewZ68K11T1B5
  · exact NewZ68K11T1B6
  · exact NewZ68K11T1B7
  · exact NewZ68K11T1B8
  · exact NewZ68K11T1B9
  · exact NewZ68K11T1B10
  · exact NewZ68K11T1B11
  · exact NewZ68K11T1B12
  · exact NewZ68K11T1B13
  · exact NewZ68K11T1B14
  · exact NewZ68K11T1B15

namespace UniversalSwap
def rho (p : List ℕ) (w : ℕ) : ℕ := p.foldr (fun i x => 2 * x + (w.testBit i).toNat) 0
lemma rho_cons (a : ℕ) (p : List ℕ) (w : ℕ) : rho (a :: p) w = 2 * rho p w + (w.testBit a).toNat := rfl
lemma rho_bit (p : List ℕ) (w i : ℕ) : (rho p w).testBit i = (decide (i < p.length) && w.testBit (p.getD i 0)) := by
  induction p generalizing i with
  | nil => simp [rho]
  | cons a p ih =>
    rw [rho_cons]
    have hb : (w.testBit a).toNat ≤ 1 := by cases w.testBit a <;> simp
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have : (2 * rho p w + (w.testBit a).toNat) % 2 = (w.testBit a).toNat := by omega
      rw [this]
      cases hh : w.testBit a <;> simp [hh]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * rho p w + (w.testBit a).toNat) / 2 = rho p w := by omega
      rw [this, ih]
      simp
lemma rho_zero (p : List ℕ) : rho p 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [rho_bit]; simp
lemma rho_or (p : List ℕ) (a b : ℕ) : rho p (a ||| b) = rho p a ||| rho p b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, rho_bit, rho_bit, rho_bit, Nat.testBit_or]
  cases decide (i < p.length) <;> simp
lemma rho_and (p : List ℕ) (a b : ℕ) : rho p (a &&& b) = rho p a &&& rho p b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, rho_bit, rho_bit, rho_bit, Nat.testBit_and]
  cases decide (i < p.length) <;> simp
lemma rho_xor (p : List ℕ) (a b : ℕ) : rho p (a ^^^ b) = rho p a ^^^ rho p b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, rho_bit, rho_bit, rho_bit, Nat.testBit_xor]
  cases decide (i < p.length) <;> simp
lemma rho_op (p : List ℕ) (d : Bool) (a b : ℕ) : rho p (op d a b) = op d (rho p a) (rho p b) := by
  cases d <;> simp [op, rho_or, rho_and]

theorem stepsMap (p : List Nat) {m t k u : Nat} {s : Set Nat}
    (h : Steps m t k u s) : Steps (rho p m) (rho p t) k u (rho p '' s) := by
  induction h with
  | done h => exact .done (Set.mem_image_of_mem _ h)
  | un ha _ ih =>
    rw [Set.image_insert_eq, rho_xor] at ih
    exact .un (Set.mem_image_of_mem _ ha) ih
  | bi ha hb _ ih =>
    rw [Set.image_insert_eq, rho_op] at ih
    exact .bi (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb) ih

def selectedChunks : List (Nat × List Nat) := [(0,[0,1,2,3]),(4,[8,9,10,11]),(4,[16,17,18,19]),(4,[24,25,26,27]),(4,[32,33,34,35]),(4,[40,41,42,43]),(4,[48,49,50,51]),(4,[56,57,58,59]),(68,[64,65,66,67]),(4,[72,73,74,75]),(4,[80,81,82,83]),(4,[88,89,90,91]),(4,[96,97,98,99]),(4,[104,105,106,107]),(4,[112,113,114,115]),(4,[120,121,122,123]),(68,[9,9,9,9]),(4,[9,9]),(2,[9]),(1,[9]),(1,[9,9,9]),(2,[9]),(1,[11,11]),(7,[17,17,17,17]),(4,[17,17]),(2,[17]),(1,[17]),(1,[17,17,17]),(2,[17]),(1,[18,18,18,18]),(4,[18,18]),(2,[18]),(1,[18]),(1,[18,18,18]),(2,[18]),(1,[19]),(9,[25]),(1,[26,26]),(6,[34,34,34,34]),(4,[34,34]),(2,[34]),(1,[34]),(1,[34,34,34]),(2,[34]),(1,[35,35]),(31,[40,40,40,40]),(4,[40,40]),(2,[40]),(1,[40]),(1,[40,40,40]),(2,[40]),(1,[41]),(1,[42]),(5,[49,49]),(1,[50]),(4,[56,56]),(148,[65,65,65,65]),(4,[65,65]),(2,[65]),(1,[65]),(1,[65,65,65]),(2,[65]),(1,[66,66,66,66]),(4,[66,66]),(2,[66]),(1,[66]),(1,[66,66,66]),(2,[66]),(1,[67]),(30,[72,72,72,72]),(4,[72,72]),(2,[72]),(1,[72]),(1,[72,72,72]),(2,[72]),(1,[74]),(5,[80,80,80,80]),(4,[80,80]),(2,[80]),(1,[80]),(1,[80,80,80]),(2,[80]),(3,[88]),(3,[96,96,96,96]),(4,[96,96]),(2,[96]),(1,[96]),(1,[96,96,96]),(2,[96]),(1,[97]),(1,[112]),(26,[9,17,18,34]),(1,[40]),(5,[65,66]),(1,[72,80,96]),(2,[9,17,18,34]),(1,[40]),(5,[65,66]),(1,[72,80,96]),(2,[9,17,18,34]),(1,[40]),(5,[65,66]),(1,[72,80,96]),(2,[9,11,17,18,19,34,35]),(1,[40]),(6,[65,66,67]),(1,[72,80,96]),(92,[9,17,18,34]),(1,[40]),(5,[65,66]),(1,[72,80,96]),(2,[9,11,17,18,26,34]),(1,[40,42]),(6,[65,66]),(1,[72,74,80,96]),(49,[9,17,18,34]),(1,[40]),(5,[65,66]),(1,[72,80,96]),(26,[9,17,18,25,26,34]),(1,[40,56]),(6,[65,66]),(1,[72,80,88,96]),(26,[9,17,18,34]),(1,[40]),(5,[65,66]),(1,[72,80,96]),(2,[9,17,18,34,35]),(2,[40,41,49]),(6,[65,66]),(1,[72,80,96,97]),(2,[9,17,18,34]),(1,[40,49,50]),(1,[56]),(6,[65,66]),(1,[72,80,96,112]),(46,[9,17,18,34]),(1,[40]),(5,[65,66]),(1,[72,80,96]),(258,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(1,[3,10]),(7,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(1,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(1,[3]),(9,[24]),(1,[10,24]),(6,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(1,[3,33]),(31,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(1,[33]),(1,[10]),(5,[33,48]),(1,[48]),(4,[24,48]),(148,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(1,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(1,[3]),(30,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(1,[10]),(5,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(3,[24]),(3,[0,1,2,3]),(4,[8,10]),(2,[16]),(1,[24]),(1,[32,33,48]),(2,[64]),(1,[33]),(1,[48]),(26,[0,0,0,0]),(1,[0]),(5,[0,0]),(1,[0,0,0]),(2,[1,1,1,1]),(1,[1]),(5,[1,1]),(1,[1,1,1]),(2,[2,2,2,2]),(1,[2]),(5,[2,2]),(1,[2,2,2]),(2,[3,3,3,3,3,3,3]),(1,[3]),(6,[3,3,3]),(1,[3,3,3]),(92,[8,8,8,8]),(1,[8]),(5,[8,8]),(1,[8,8,8]),(2,[10,10,10,10,10,10]),(1,[10,10]),(6,[10,10]),(1,[10,10,10,10]),(49,[16,16,16,16]),(1,[16]),(5,[16,16]),(1,[16,16,16]),(26,[24,24,24,24,24,24]),(1,[24,24]),(6,[24,24]),(1,[24,24,24,24]),(26,[32,32,32,32]),(1,[32]),(5,[32,32]),(1,[32,32,32]),(2,[33,33,33,33,33]),(2,[33,33,33]),(6,[33,33]),(1,[33,33,33,33]),(2,[48,48,48,48]),(1,[48,48,48]),(1,[48]),(6,[48,48]),(1,[48,48,48,48]),(46,[64,64,64,64]),(1,[64]),(5,[64,64]),(1,[64,64,64])]
def selectRows := selectedChunks.flatMap fun e => List.replicate e.1 4 ++ e.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mapMask : rho selectRows (mz 132) = mz 68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mapTarget : rho selectRows (tz 132) = tz 68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mapInputs : (rawP.all fun w => rawP.any fun v => rho selectRows (w &&& mz 132) == (v &&& mz 68)) = true := by decide +kernel

lemma twinFloor (t h : Nat) (bounded : HasGrade t (68,h)) : HasGrade t (132,h) := by
  intro q u hu hq st
  have mapped := stepsMap selectRows st
  simp only [mapMask,mapTarget] at mapped
  apply bounded q u hu hq (mapped.widen ?_)
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with ⟨w,hw,rfl⟩ | h0 | hm
  · have hw' : w ∈ rawP := by simpa [rawL] using hw
    obtain ⟨v,hv,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp mapInputs w hw')
    exact Or.inl ⟨v,by simpa [rawL] using hv,Nat.eq_of_beq_eq_true eq⟩
  · exact Or.inr (Or.inl (by rw [h0,rho_zero]))
  · exact Or.inr (Or.inr (by rw [show x = mz 132 from hm,mapMask]; rfl))
end UniversalSwap

namespace RangeBridge
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootMono13 : HasGrade 0 (4,13) := by
  apply certifiedBand RangeBounds.grades2 4 13 0 (by decide) (by decide)
  · exact fun e he => lowerNegBudget (RangeBounds.grades2_ok e he)
  · omega
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootSigned12 : HasGrade 1 (4,12) := by
  apply certifiedBand RangeBounds.grades2 4 12 1 (by decide) (by decide)
  · exact RangeBounds.grades2_ok
  · intro _; exact rootMono13.mono (by decide)
  · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ68K11T1Bound : HasGrade 1 (68,11) := by
  apply gradeStepAny (Q := pr RangeBounds.grades3 68) (M := NewZ68K11T1Cases) (by decide +kernel) (by decide) (by decide)
  · intro _; exact RangeBounds.floors2_ok (68,11) (by decide +kernel)
  · exact RangeBounds.grades2_ok (68,10) (by decide +kernel)
  · exact fun e he => RangeBounds.grades3_ok e (List.mem_of_mem_filter he)
  · exact NewZ68K11T1Cover
  · intro p hp
    have same : pr RangeBounds.grades3 68 = pr grades3 68 := by decide +kernel
    rw [same]
    exact NewZ68K11T1Pass p hp
lemma NewZ132K11T1Bound : HasGrade 1 (132,11) := UniversalSwap.twinFloor 1 11 NewZ68K11T1Bound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NewZ4K13T1Bound : HasGrade 1 (4,13) := by
  apply gradeStepAny (Q := pr RangeBounds.grades2 4) (M := NewZ4K13T1Cases) (by decide +kernel) (by decide) (by decide)
  · intro _; exact rootMono13
  · exact rootSigned12
  · exact fun e he => RangeBounds.grades2_ok e (List.mem_of_mem_filter he)
  · exact NewZ4K13T1Cover
  · intro p hp
    have same : pr RangeBounds.grades2 4 = pr grades2 4 := by decide +kernel
    rw [same]
    exact NewZ4K13T1Pass p hp
end RangeBridge

lemma NewZ68K11T1Bound : HasGrade 1 (68,11) := RangeBridge.NewZ68K11T1Bound

lemma NewZ132K11T1Bound : HasGrade 1 (132,11) := RangeBridge.NewZ132K11T1Bound

def liftWheel (e : ℕ × ℕ) : ℕ × ℕ :=
  if e.1 = 68 then (68,11) else if e.1 = 132 then (132,11) else e

def wheelBounds : List (ℕ × ℕ) := grades2.map liftWheel

lemma wheelBounds_ok : ∀ e ∈ wheelBounds, HasGrade 1 e := by
  intro e mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  unfold liftWheel
  split
  · exact NewZ68K11T1Bound
  · split
    · exact NewZ132K11T1Bound
    · exact grades2_ok p hp

end PEqualNP.Outside.L_meta_52180

namespace PEqualNP.Outside.L_meta_52180.BinarySearch.Seeded
def wires (xs : List Nat) (z : Nat) : Set Nat := {x | ∃ w ∈ xs, x = w &&& mz z}
lemma projectWires {xs : List Nat} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ wires xs Z) : Im (mz Z') S ⊆ wires xs Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
open Classical in
noncomputable def rank (xs : List Nat) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ wires xs Z then 3 else 0
lemma rank_set (xs : List Nat) (Z : ℕ) : {x | rank xs Z x ≠ 0} = wires xs Z := by
  ext x; simp only [rank, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma rank_R (xs : List Nat) (Z : ℕ) : RR (rank xs Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, rank xs Z x ≠ 0 → rank xs Z x = 3 := by
    intro x hx; unfold rank at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma rank_R2 (xs : List Nat) (Z : ℕ) : ∀ d a b, (rank xs Z a = 0 ∨ rank xs Z b = 0) → Al (rank xs Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
noncomputable def check (xs : List Nat) (must : Nat) (Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m xs) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    must) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma reject {xs : List Nat} {must : Nat} {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (initialGood : ∀ w ∈ xs, Good (lz Z) (w &&& mz Z))
    (initialMust : must = 0 ∨ must ∈ S) (hp : pOk Z Q = true) (hL : L ≤ 16 + t) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (wires xs e.1))) (hSW : (S : Set ℕ) ⊆ wires xs Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : NoShort (mz Z) (tz Z) k t (C (mz Z) (wires xs Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, check xs must Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, lower.mono (C_mono hSW)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (projectWires h3 hSW)))
  have htk := hm.size.2
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) xs
  set v := (avl (PZ Q) (mz Z) xs).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) xs) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = rank xs Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ wires xs Z := ⟨x, hx, rfl⟩
    change 3 = rank xs Z (x &&& mz Z)
    rw [rank, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact initialGood x hx
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP must v = true := hasP_ok (initialMust.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [check, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (rank_R xs Z) (rank_R2 xs Z) hMf all hst hcod (by omega) hl ?_
  intro q u hu hq hs
  rw [rank_set] at hs
  refine lower q u hu hq (hs.widen ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
end PEqualNP.Outside.L_meta_52180.BinarySearch.Seeded

namespace PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits

abbrev V := Fin 7
def unpin : V → Nat := ![0, 1, 3, 4, 5, 6, 7]
def perm : Fin 20 → V → V := ![![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 6, 5], ![0, 4, 3, 2, 1, 5, 6], ![0, 4, 3, 2, 1, 6, 5], ![1, 0, 4, 3, 2, 5, 6], ![1, 0, 4, 3, 2, 6, 5], ![1, 2, 3, 4, 0, 5, 6], ![1, 2, 3, 4, 0, 6, 5], ![2, 1, 0, 4, 3, 5, 6], ![2, 1, 0, 4, 3, 6, 5], ![2, 3, 4, 0, 1, 5, 6], ![2, 3, 4, 0, 1, 6, 5], ![3, 2, 1, 0, 4, 5, 6], ![3, 2, 1, 0, 4, 6, 5], ![3, 4, 0, 1, 2, 5, 6], ![3, 4, 0, 1, 2, 6, 5], ![4, 0, 1, 2, 3, 5, 6], ![4, 0, 1, 2, 3, 6, 5], ![4, 3, 2, 1, 0, 5, 6], ![4, 3, 2, 1, 0, 6, 5]]
def rep : Fin 4 → V × V := ![(0, 1), (1, 4), (2, 5), (5, 6)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem permutationsBijective : ∀ i : Fin 20,
    (∀ a b : V, perm i a = perm i b → a = b) ∧
    (∀ b : V, ∃ a : V, perm i a = b) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem coversDistinctPairs : ∀ a b : V, a ≠ b →
    ∃ (i : Fin 20) (j : Fin 4),
      (perm i (rep j).1 = a ∧ perm i (rep j).2 = b) ∨
      (perm i (rep j).1 = b ∧ perm i (rep j).2 = a) := by decide +kernel

open PEqualNP.CircuitLowerBounds

def inputWord (v : V) : Nat := rawP.getD (unpin v) 0 &&& mz 4
end PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits

namespace PEqualNP.Outside.L_meta_52180
lemma NewZ4K13T1Bound : HasGrade 1 (4,13) := RangeBridge.NewZ4K13T1Bound
end PEqualNP.Outside.L_meta_52180

namespace PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits
namespace Small
def rho (p : List ℕ) (w : ℕ) : ℕ := p.foldr (fun i x => 2 * x + (w.testBit i).toNat) 0
lemma rho_cons (a : ℕ) (p : List ℕ) (w : ℕ) : rho (a :: p) w = 2 * rho p w + (w.testBit a).toNat := rfl
lemma rho_bit (p : List ℕ) (w i : ℕ) : (rho p w).testBit i = (decide (i < p.length) && w.testBit (p.getD i 0)) := by
  induction p generalizing i with
  | nil => simp [rho]
  | cons a p ih =>
    rw [rho_cons]
    have hb : (w.testBit a).toNat ≤ 1 := by cases w.testBit a <;> simp
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have : (2 * rho p w + (w.testBit a).toNat) % 2 = (w.testBit a).toNat := by omega
      rw [this]
      cases hh : w.testBit a <;> simp [hh]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * rho p w + (w.testBit a).toNat) / 2 = rho p w := by omega
      rw [this, ih]
      simp
lemma rho_zero (p : List ℕ) : rho p 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [rho_bit]; simp
lemma rho_or (p : List ℕ) (a b : ℕ) : rho p (a ||| b) = rho p a ||| rho p b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, rho_bit, rho_bit, rho_bit, Nat.testBit_or]
  cases decide (i < p.length) <;> simp
lemma rho_and (p : List ℕ) (a b : ℕ) : rho p (a &&& b) = rho p a &&& rho p b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, rho_bit, rho_bit, rho_bit, Nat.testBit_and]
  cases decide (i < p.length) <;> simp
lemma rho_xor (p : List ℕ) (a b : ℕ) : rho p (a ^^^ b) = rho p a ^^^ rho p b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, rho_bit, rho_bit, rho_bit, Nat.testBit_xor]
  cases decide (i < p.length) <;> simp
lemma rho_op (p : List ℕ) (d : Bool) (a b : ℕ) : rho p (op d a b) = op d (rho p a) (rho p b) := by
  cases d <;> simp [op, rho_or, rho_and]

def assignmentBits : Fin 20 → List Nat := ![[1,2,8,16,32,64,128],[1,2,8,16,32,128,64],[1,32,16,8,2,64,128],[1,32,16,8,2,128,64],[2,1,32,16,8,64,128],[2,1,32,16,8,128,64],[2,8,16,32,1,64,128],[2,8,16,32,1,128,64],[8,2,1,32,16,64,128],[8,2,1,32,16,128,64],[8,16,32,1,2,64,128],[8,16,32,1,2,128,64],[16,8,2,1,32,64,128],[16,8,2,1,32,128,64],[16,32,1,2,8,64,128],[16,32,1,2,8,128,64],[32,1,2,8,16,64,128],[32,1,2,8,16,128,64],[32,16,8,2,1,64,128],[32,16,8,2,1,128,64]]
def rows (i : Fin 20) : List Nat :=
  (assignmentBits i).foldl (fun rs bit => rs ++ rs.map (fun r => r+bit)) [0]
def mask : Nat := (2^128-1)
def target : Nat := (fromWords64 [0xfffffffffffffffe,0xfffffffefefceea0])
def input : V → Nat := ![(fromWords64 [0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa]), (fromWords64 [0xcccccccccccccccc,0xcccccccccccccccc]), (fromWords64 [0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0]), (fromWords64 [0xff00ff00ff00ff00,0xff00ff00ff00ff00]), (fromWords64 [0xffff0000ffff0000,0xffff0000ffff0000]), (fromWords64 [0xffffffff00000000,0xffffffff00000000]), (fromWords64 [0xffffffffffffffff,0])]
def oldMask : Nat := word2
lemma oldMaskEq : mz 4 = oldMask := by decide +kernel
def oldTarget : Nat := (fromWords64 [0x1eff78000001ef,0xf7beffbbdf7ff3ef,0x7fbc000001f7fefc,0x1eff7800000,0x7dffbf7bfd,0xe000000000000000,0x3dffbfbdf,0xef7bfdef7fbc5ea6,0x1eabd4c3c45ea61e,0xaf530f00000002b,0xd4c3d7a987a2bd4c,0x3c42f530f02bd4c3,0xc015ea61ebd4c3c6,0x160abd4c3c000000,0x6bd4c3c0d0057a9,0x87af530f01af530f,0xf0f0f0f0f0f0f0f,0xf0f0f0f0f0f0f0e,0xf0f0f0f0f0f0f0e,0xf0e0f0c0e0e0a00])
lemma oldTargetEq : tz 4 = oldTarget := by decide +kernel
def oldInput : V → Nat := ![word14, word11, word15, word18, word16, word12, word17]
lemma oldInputEq : ∀ v : V, inputWord v = oldInput v := by decide +kernel
lemma rowMask : ∀ i : Fin 20, rho (rows i) (mz 4) = mask := by rw [oldMaskEq]; decide +kernel
lemma rowTarget : ∀ i : Fin 20, rho (rows i) (tz 4) = target := by rw [oldTargetEq]; decide +kernel
lemma rowInput : ∀ (i : Fin 20) (v : V), rho (rows i) (inputWord (perm i v)) = input v := by simp only [oldInputEq]; decide +kernel
end Small
end PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits

namespace PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small
abbrev oldBase := C (mz 4) (WZ [] 4)
abbrev base := C mask (Set.range input)

theorem stepsMap (p : List Nat) {m t k u : Nat} {s : Set Nat}
    (h : Steps m t k u s) : Steps (rho p m) (rho p t) k u (rho p '' s) := by
  induction h with
  | done h => exact .done (Set.mem_image_of_mem _ h)
  | un ha _ ih =>
    rw [Set.image_insert_eq, rho_xor] at ih
    exact .un (Set.mem_image_of_mem _ ha) ih
  | bi ha hb _ ih =>
    rw [Set.image_insert_eq, rho_op] at ih
    exact .bi (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb) ih

theorem oldMembers {w : Nat} (hw : w ∈ oldBase) :
    w = 0 ∨ w = mz 4 ∨ ∃ v, w = inputWord v := by
  rcases hw with ⟨a, ha, rfl⟩ | h
  · have casesOf : ∀ b ∈ rawP, b &&& mz 4 = 0 ∨ ∃ v : V, b &&& mz 4 = inputWord v := by
      have table : rawP.all (fun b => decide (b &&& mz 4 = 0 ∨ ∃ v : V, b &&& mz 4 = inputWord v)) = true := by
        decide +kernel
      intro b hb
      exact of_decide_eq_true (List.all_eq_true.mp table b hb)
    have aIn : a ∈ rawP := by simpa [rawL] using ha
    exact (casesOf a aIn).imp_right Or.inr
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma imageBase (i : Fin 20) : rho (rows i) '' oldBase ⊆ base := by
  rintro _ ⟨w,hw,rfl⟩
  rcases oldMembers hw with rfl | rfl | ⟨v,rfl⟩
  · exact Or.inr (Or.inl (rho_zero _))
  · exact Or.inr (Or.inr (rowMask i))
  · obtain ⟨a,rfl⟩ := (permutationsBijective i).2 v
    exact Or.inl ⟨a,(rowInput i a).symm⟩

lemma mapTail {w k u} (i : Fin 20) (s : Steps (mz 4) (tz 4) k u (insert w oldBase)) :
    Steps mask target k u (insert (rho (rows i) w) base) := by
  have h := stepsMap (rows i) s
  rw [rowMask i, rowTarget i, Set.image_insert_eq] at h
  exact h.widen (Set.insert_subset_insert (imageBase i))

lemma oldInputMember (v : V) : inputWord v ∈ oldBase := by
  left
  exact ⟨rawP.getD (unpin v) 0, by
    have hv : ∀ i : V, rawP.getD (unpin i) 0 ∈ rawP := by decide +kernel
    simpa [rawL] using hv v, rfl⟩

theorem binaryRepresentatives {k u : Nat} (d : Bool)
    (h : ∀ j : Fin 4, ¬ Steps mask target k u
      (insert (op d (input (rep j).1) (input (rep j).2)) base)) :
    ∀ a b : V, a ≠ b → ¬ Steps (mz 4) (tz 4) k u
      (insert (op d (inputWord a) (inputWord b)) oldBase) := by
  intro a b distinct tail
  obtain ⟨i,j,first | second⟩ := coversDistinctPairs a b distinct
  · rcases first with ⟨rfl,rfl⟩
    have mapped := mapTail i tail
    rw [rho_op, rowInput, rowInput] at mapped
    exact h j mapped
  · rcases second with ⟨rfl,rfl⟩
    have mapped := mapTail i tail
    rw [rho_op, rowInput, rowInput, op_comm] at mapped
    exact h j mapped

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma baseMasked {w : Nat} (hw : w ∈ oldBase) : w &&& mz 4 = w := by
  rcases oldMembers hw with rfl | rfl | ⟨v,rfl⟩
  · simp
  · simp
  · simp only [inputWord, Nat.and_assoc,Nat.and_self]

lemma opMaskLeft {w : Nat} (hw : w ∈ oldBase) (d : Bool) : op d (mz 4) w ∈ oldBase := by
  have sub := baseMasked hw
  cases d
  · simpa only [op,Bool.cond_false,Nat.and_comm (mz 4) w,sub] using hw
  · have top : mz 4 ||| w = mz 4 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have e := congrArg (fun x : Nat => x.testBit i) sub
      change (w &&& mz 4).testBit i = w.testBit i at e
      rw [Nat.testBit_and] at e
      rw [Nat.testBit_or]
      cases hm : (mz 4).testBit i <;> cases hw' : w.testBit i <;> simp_all
    simpa only [op,Bool.cond_true,top] using (show mz 4 ∈ oldBase from Or.inr (Or.inr rfl))

lemma opZeroLeft {w : Nat} (hw : w ∈ oldBase) (d : Bool) : op d 0 w ∈ oldBase := by
  cases d
  · simpa [op] using (show 0 ∈ oldBase from Or.inr (Or.inl rfl))
  · simpa [op] using hw

open BinarySearch.Seeded
inductive Seed where
  | binary (d : Bool) (a b : V)
  | negative (a : V)
def originalWord (v : V) := rawP.getD (unpin v) 0
def Seed.word : Seed → Nat
  | .binary d a b => op d (originalWord a) (originalWord b)
  | .negative a => originalWord a ^^^ mz 4
def Seed.smallWord : Seed → Nat
  | .binary d a b => op d (input a) (input b)
  | .negative a => input a ^^^ mask
def Seed.nots : Seed → Nat
  | .binary _ _ _ => 1
  | .negative _ => 0
abbrev projectionSeed := Seed.binary true 2 5

def Seed.sources (s : Seed) := s.word :: rawP
def Seed.copy (s : Seed) (z : Nat) : Bool :=
  let m := mz z
  let w := s.word &&& m
  w == 0 || w == m || rawP.any (fun r => (r &&& m) == w)
def Seed.cost (s : Seed) (z : Nat) : Nat :=
  match s with
  | .negative _ => 0
  | .binary _ _ _ => if s.copy z then 0 else 1
def Seed.table (s : Seed) := (pr wheelBounds 4).map (fun e => (e.1, e.2 - s.cost e.1))
def allBits : Nat := 2^97 - 1
lemma allCovered : mFull [(allBits,1)] = true := by decide +kernel

def seedAnd0 : Seed := .binary false 0 1
def wiresAnd0 : List W := [⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩,⟨word83,word84,0,word84,3⟩]

def expandChunks : List (Nat × List Nat) := [(0,[0,1,2,3]),(4,[4,5,6,7]),(4,[8,9,10,11]),(4,[12,13,14,15]),(4,[16,17,18,19]),(4,[20,21,22,23]),(4,[24,25,26,27]),(4,[28,29,30,31]),(4,[32,33,34,35]),(4,[36,37,38,39]),(4,[40,41,42,43]),(4,[44,45,46,47]),(4,[48,49,50,51]),(4,[52,53,54,55]),(4,[56,57,58,59]),(4,[60,61,62,63]),(4,[64,65,66,67]),(4,[68,69,70,71]),(4,[72,73,74,75]),(4,[76,77,78,79]),(4,[80,81,82,83]),(4,[84,85,86,87]),(4,[88,89,90,91]),(4,[92,93,94,95]),(4,[96,97,98,99]),(4,[100,101,102,103]),(4,[104,105,106,107]),(4,[108,109,110,111]),(4,[112,113,114,115]),(4,[116,117,118,119]),(4,[120,121,122,123]),(4,[124,125,126,127]),(4,[5,5,5,5]),(4,[5,5]),(2,[5]),(1,[5]),(1,[5,5,5,5]),(1,[5]),(1,[7,7]),(7,[9,9,9,9]),(4,[9,9]),(2,[9]),(1,[9]),(1,[9,9,9,9]),(1,[9]),(1,[10,10,10,10]),(4,[10,10]),(2,[10]),(1,[10]),(1,[10,10,10,10]),(1,[10]),(1,[11]),(9,[13]),(1,[14,14]),(6,[18,18,18,18]),(4,[18,18]),(2,[18]),(1,[18]),(1,[18,18,18,18]),(1,[18]),(1,[19,19]),(31,[20,20,20,20]),(4,[20,20]),(2,[20]),(1,[20]),(1,[20,20,20,20]),(1,[20]),(1,[21]),(1,[22]),(5,[25,25]),(1,[26]),(4,[28,28]),(3,[33,33,33,33]),(4,[33,33]),(2,[33]),(1,[33]),(1,[33,33,33,33]),(1,[33]),(1,[34,34,34,34]),(4,[34,34]),(2,[34]),(1,[34]),(1,[34,34,34,34]),(1,[34]),(1,[35]),(9,[36,36,36,36]),(4,[36,36]),(2,[36]),(1,[36]),(1,[36,36,36,36]),(1,[36]),(1,[38]),(6,[40,40,40,40]),(4,[40,40]),(2,[40]),(1,[40]),(1,[40,40,40,40]),(1,[40]),(4,[44]),(3,[48,48,48,48]),(4,[48,48]),(2,[48]),(1,[48]),(1,[48,48,48,48]),(1,[48]),(1,[49]),(3,[56]),(1,[65,65,65,65]),(4,[65,65]),(2,[65]),(1,[65]),(1,[65,65,65,65]),(1,[65]),(1,[66,66,66,66]),(4,[66,66]),(2,[66]),(1,[66]),(1,[66,66,66,66]),(1,[66]),(1,[67]),(30,[68,68,68,68]),(4,[68,68]),(2,[68]),(1,[68]),(1,[68,68,68,68]),(1,[68]),(1,[70]),(5,[72,72,72,72]),(4,[72,72]),(2,[72]),(1,[72]),(1,[72,72,72,72]),(1,[72]),(3,[76]),(3,[80,80,80,80]),(4,[80,80]),(2,[80]),(1,[80]),(1,[80,80,80,80]),(1,[80]),(1,[81]),(1,[88]),(1,[96,96,96,96]),(4,[96,96]),(2,[96]),(1,[96]),(1,[96,96,96,96]),(1,[96]),(3,[5,9,10,18]),(1,[20,33,34,36,40,48,65,66]),(1,[68,72,80,96]),(1,[5,9,10,18]),(1,[20,33,34,36,40,48,65,66]),(1,[68,72,80,96]),(1,[5,9,10,18]),(1,[20,33,34,36,40,48,65,66]),(1,[68,72,80,96]),(1,[5,7,9,10,11,18,19]),(1,[20,33,34,35,36,40,48,65,66,67]),(1,[68,72,80,96]),(91,[5,9,10,18]),(1,[20,33,34,36,40,48,65,66]),(1,[68,72,80,96]),(1,[5,7,9,10,14,18]),(1,[20,22,33,34,36,38,40,48,65,66]),(1,[68,70,72,80,96]),(48,[5,9,10,18]),(1,[20,33,34,36,40,48,65,66]),(1,[68,72,80,96]),(25,[5,9,10,13,14,18]),(1,[20,28,33,34,36,40,44,48,65,66]),(1,[68,72,76,80,96]),(25,[5,9,10,18]),(1,[20,33,34,36,40,48,65,66]),(1,[68,72,80,96]),(1,[5,9,10,18,19]),(2,[20,21,25,33,34,36,40,48,49,65,66]),(1,[68,72,80,81,96]),(1,[5,9,10,18]),(1,[20,25,26]),(1,[28,33,34,36,40,48,56,65,66]),(1,[68,72,80,88,96]),(1,[5,9,10,18]),(1,[20,33,34,36,40,48,65,66]),(1,[68,72,80,96]),(26,[5,9,10,18]),(1,[20,33,34,36,40,48,65,66]),(1,[68,72,80,96]),(257,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[3,6]),(7,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[3]),(9,[12]),(1,[6,12]),(6,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[3,17]),(31,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[17]),(1,[6]),(5,[17,24]),(1,[24]),(4,[12,24]),(3,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[3]),(9,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[6]),(6,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(4,[12]),(3,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[17]),(3,[24]),(1,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[3]),(30,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[6]),(5,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(3,[12]),(3,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(1,[17]),(1,[24]),(1,[0,1,2,3]),(4,[4,6]),(2,[8]),(1,[12]),(1,[16,17,24,32]),(1,[64]),(3,[0,0,0,0]),(1,[0,0,0,0,0,0,0,0]),(1,[0,0,0,0]),(1,[1,1,1,1]),(1,[1,1,1,1,1,1,1,1]),(1,[1,1,1,1]),(1,[2,2,2,2]),(1,[2,2,2,2,2,2,2,2]),(1,[2,2,2,2]),(1,[3,3,3,3,3,3,3]),(1,[3,3,3,3,3,3,3,3,3,3]),(1,[3,3,3,3]),(91,[4,4,4,4]),(1,[4,4,4,4,4,4,4,4]),(1,[4,4,4,4]),(1,[6,6,6,6,6,6]),(1,[6,6,6,6,6,6,6,6,6,6]),(1,[6,6,6,6,6]),(48,[8,8,8,8]),(1,[8,8,8,8,8,8,8,8]),(1,[8,8,8,8]),(25,[12,12,12,12,12,12]),(1,[12,12,12,12,12,12,12,12,12,12]),(1,[12,12,12,12,12]),(25,[16,16,16,16]),(1,[16,16,16,16,16,16,16,16]),(1,[16,16,16,16]),(1,[17,17,17,17,17]),(2,[17,17,17,17,17,17,17,17,17,17,17]),(1,[17,17,17,17,17]),(1,[24,24,24,24]),(1,[24,24,24]),(1,[24,24,24,24,24,24,24,24,24]),(1,[24,24,24,24,24]),(1,[32,32,32,32]),(1,[32,32,32,32,32,32,32,32]),(1,[32,32,32,32]),(26,[64,64,64,64]),(1,[64,64,64,64,64,64,64,64]),(1,[64,64,64,64])]
def expandRows : List Nat :=
  expandChunks.flatMap fun p => List.replicate p.1 128 ++ p.2
lemma expandMask : rho expandRows mask = mz 4 := by rw [oldMaskEq]; decide +kernel
lemma expandTarget : rho expandRows target = tz 4 := by rw [oldTargetEq]; decide +kernel
lemma expandInput : ∀ v : V, rho expandRows (input v) = inputWord v := by simp only [oldInputEq]; decide +kernel
lemma expandBase : rho expandRows '' base ⊆ oldBase := by
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with ⟨v,rfl⟩ | hz | hm
  · rw [expandInput]; exact oldInputMember _
  · rw [hz,rho_zero]; exact Or.inr (Or.inl rfl)
  · rw [show x = mask from hm,expandMask]; exact Or.inr (Or.inr rfl)
lemma maskedOp (d : Bool) (a b m : Nat) :
    op d a b &&& m = op d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and,op_bit]
  cases d <;> cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> rfl
lemma maskedXor (a b m : Nat) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> rfl
lemma expandSeed (s : Seed) : rho expandRows s.smallWord = s.word &&& mz 4 := by
  cases s with
  | binary d a b => simp only [Seed.smallWord,Seed.word,rho_op,expandInput,maskedOp,inputWord,originalWord]
  | negative a => simp only [Seed.smallWord,Seed.word,rho_xor,expandInput,expandMask,maskedXor,Nat.and_self,inputWord,originalWord]
lemma toPacked {s : Seed} {k t} (h : Steps mask target k t (insert s.smallWord base)) :
    Steps (mz 4) (tz 4) k t (insert (s.word &&& mz 4) oldBase) := by
  have e := stepsMap expandRows h
  rw [expandMask,expandTarget,Set.image_insert_eq,expandSeed] at e
  exact e.widen (Set.insert_subset_insert expandBase)

open BinarySearch.Seeded
abbrev oldAt (z : Nat) := C (mz z) (WZ [] z)
lemma rawIn (v : V) : originalWord v ∈ rawP := by
  exact (by decide +kernel : ∀ w : V, originalWord w ∈ rawP) v

lemma rawInBase {x : Nat} (h : x ∈ rawP) (z : Nat) : x &&& mz z ∈ oldAt z :=
  Or.inl ⟨x,by simpa only [rawL,List.map_nil,List.append_nil] using h,rfl⟩

lemma sourcesBase (s : Seed) (z : Nat) :
    C (mz z) (wires s.sources z) = insert (s.word &&& mz z) (oldAt z) := by
  ext x
  simp only [C, wires, Seed.sources, WZ, rawL, List.map_nil, List.append_nil,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq,
    List.mem_cons, exists_eq_or_imp]
  exact or_assoc

lemma copyMember {s : Seed} {z : Nat} (h : s.copy z = true) : s.word &&& mz z ∈ oldAt z := by
  simp only [Seed.copy,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
  rcases h with (zero | mask) | ⟨v,hv,hw⟩
  · exact Or.inr (Or.inl zero)
  · exact Or.inr (Or.inr mask)
  · rw [← hw]
    exact rawInBase hv z

lemma prependBinary {d : Bool} {a b : V} {z q u : Nat}
    (h : Steps (mz z) (tz z) q u (insert ((Seed.binary d a b).word &&& mz z) (oldAt z))) :
    Steps (mz z) (tz z) (q+1) u (oldAt z) := by
  simp only [Seed.word,maskedOp] at h
  exact .bi (rawInBase (rawIn a) z) (rawInBase (rawIn b) z) h

lemma prependUnary {a : V} {z q u : Nat} (sub : mz z &&& mz 4 = mz z)
    (h : Steps (mz z) (tz z) q u (insert ((Seed.negative a).word &&& mz z) (oldAt z))) :
    Steps (mz z) (tz z) (q+1) (u+1) (oldAt z) := by
  have back : mz 4 &&& mz z = mz z := by rw [Nat.and_comm]; exact sub
  simp only [Seed.word,maskedXor,back] at h
  exact .un (rawInBase (rawIn a) z) h

lemma tableOk (s : Seed) : pOk 4 s.table = true := by
  have hp : pOk 4 (pr wheelBounds 4) = true := by decide +kernel
  simp only [pOk,Bool.and_eq_true,List.all_eq_true] at hp ⊢
  refine ⟨hp.1,?_⟩
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  exact hp.2 v hv

lemma tableSound (s : Seed) : ∀ e ∈ s.table, ∀ q u, u ≤ s.nots → q < e.2 + u →
    ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (wires s.sources e.1)) := by
  intro e he q u hu hq st
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨z,l⟩ := v
  have baseFloor := wheelBounds_ok (z,l) (List.mem_of_mem_filter hv)
  have sub : mz z &&& mz 4 = mz z := by
    have hp : pOk 4 (pr wheelBounds 4) = true := by decide +kernel
    simp only [pOk,Bool.and_eq_true,List.all_eq_true] at hp
    exact Nat.eq_of_beq_eq_true ((hp.2 (z,l) hv).1.1)
  rw [sourcesBase] at st
  change q < l - s.cost z + u at hq
  cases s with
  | negative a =>
    change u ≤ 0 at hu
    change q < l - 0 + u at hq
    exact baseFloor _ _ (by omega) (by change q+1 < l+(u+1); omega) (prependUnary sub st)
  | binary d a b =>
    change u ≤ 1 at hu
    by_cases h : (Seed.binary d a b).copy z = true
    · simp [Seed.cost,h] at hq
      exact baseFloor q u hu hq (st.widen (Set.insert_subset (copyMember h) Set.Subset.rfl))
    · have hc : (Seed.binary d a b).cost z = 1 := by simp [Seed.cost,h]
      rw [hc] at hq
      by_cases pos : 0 < l
      · exact baseFloor _ _ hu (by change q+1 < l+u; omega) (prependBinary st)
      · have hcnt := st.signCount
        omega

open BinarySearch.Seeded
lemma goodSources (s : Seed) : ∀ w ∈ s.sources, Good (lz 4) (w &&& mz 4) := by
  have raw : ∀ w ∈ rawP, Good (lz 4) (w &&& mz 4) := by
    intro w hw
    exact wire_good (by simpa only [rawG,rawL,six,List.map_nil,List.append_nil] using hw) 4
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hr
  · cases s with
    | binary d a b =>
      rw [Seed.word,maskedOp]; exact op_good d (raw _ (rawIn a)) (raw _ (rawIn b))
    | negative a =>
      rw [Seed.word,maskedXor,Nat.and_self]
      have g := raw _ (rawIn a)
      constructor
      · intro i j h hi hj
        rw [Nat.testBit_xor,Nat.testBit_xor,g.1 i j h hi hj,(lz_lg 4 i hi).1.1,(lz_lg 4 j hj).1.1]
      · intro i j h hi hj
        rw [Nat.testBit_xor,Nat.testBit_xor,g.2 i j h hi hj,(lz_lg 4 i hi).1.2.1,(lz_lg 4 j hj).1.2.1]
  · exact raw _ hr

open BinarySearch.Seeded
noncomputable def monoSeedTest (s : Seed) (h ph : Nat) :=
  check s.sources (s.word &&& mz 4) s.table 4 12 0 h ph

theorem monoSeedBound (d : Bool) (a b : V) (M : List (Nat × Nat)) (full : mFull M = true)
    (tested : ∀ p ∈ M, monoSeedTest (.binary d a b) p.1 p.2 = false) :
    ¬ Steps mask target 12 0 (insert (Seed.binary d a b).smallWord base) := by
  let s := Seed.binary d a b
  intro h
  have st := toPacked (s := s) h
  rw [← sourcesBase] at st
  have low : NoShort (mz 4) (tz 4) 12 0 (C (mz 4) (wires s.sources 4)) := by
    rw [sourcesBase]
    intro q u hu hq tail
    obtain rfl : u = 0 := by omega
    have shortQ : q < 12 := by simpa using hq
    exact NewZ4K13T1Bound (q+1) 0 (by decide) (by change q+1 < 13+0; omega) (prependBinary tail)
  obtain ⟨k,t,S,hk,ht,_,hS,hl⟩ := st.liveCount
  obtain rfl : t = 0 := by omega
  have ek : k = 12 := by
    by_contra bad
    exact low k 0 le_rfl (by simp; omega) (hl.steps.widen hS)
  subst k
  have minS : Min Z0 (mz 4) (tz 4) 12 0 S :=
    ⟨hl,low.mono (by rintro x (hx | hc); exact hS hx; exact Or.inr hc)⟩
  have bits : ∀ x ∈ S, x &&& mz 4 = x := by
    intro x hx
    rcases hS hx with ⟨v,_,rfl⟩ | hz | hm
    · rw [Nat.and_assoc,Nat.and_self]
    · rw [hz]; simp
    · rw [show x = mz 4 from hm]; simp
  obtain ⟨nz,nm⟩ := minS.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self])
    (by decide +kernel) (by decide +kernel) bits
  have subset : (S : Set Nat) ⊆ wires s.sources 4 := by
    intro x hx
    rcases hS hx with h | hz | hm
    · exact h
    · exact False.elim (nz (hz ▸ hx))
    · exact False.elim (nm ((show x = mz 4 from hm) ▸ hx))
  have used : s.word &&& mz 4 ∈ S := by
    by_contra absent
    apply NewZ4K13T1Bound 12 0 (by decide) (by decide) (hl.steps.widen ?_)
    intro x hx
    have hm := hS hx
    rw [sourcesBase] at hm
    exact hm.resolve_left (fun eq => absent (eq ▸ hx))
  exact reject (L := 13) (goodSources s) (Or.inr used) (tableOk s) (by decide) (by decide)
    (fun e he q u hu => tableSound s e he q u (by change u ≤ 1; omega)) subset hl low M full tested

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem monoFirstGatesBound
    (checked : ∀ (d : Bool) (j : Fin 4), ¬ Steps mask target 12 0
      (insert (op d (input (rep j).1) (input (rep j).2)) base)) : HasGrade 0 (4,14) := by
  intro q u hu hq st
  obtain rfl : u = 0 := by omega
  change q < 14+0 at hq
  by_cases short : q < 13
  · exact NewZ4K13T1Bound _ 0 (by decide) (by change q < 13+0; omega) st
  obtain rfl : q = 13 := by omega
  cases st with
  | @bi _ _ _ d a b ha hb tail =>
    have clash (known : op d a b ∈ oldBase) : False :=
      NewZ4K13T1Bound 12 0 (by decide) (by decide) (tail.widen (Set.insert_subset known Set.Subset.rfl))
    rcases oldMembers ha with rfl | rfl | ⟨v,rfl⟩
    · exact clash (opZeroLeft hb d)
    · exact clash (opMaskLeft hb d)
    rcases oldMembers hb with rfl | rfl | ⟨w,rfl⟩
    · exact clash (by rw [op_comm]; exact opZeroLeft ha d)
    · exact clash (by rw [op_comm]; exact opMaskLeft ha d)
    by_cases same : v = w
    · subst w; exact clash (by rw [op_self]; exact ha)
    exact binaryRepresentatives d (checked d) v w same tail

noncomputable def monoSearchAnd0 (h ph : Nat) := anySub false word1 wiresAnd0 0 (fun r => BinarySearch.startv word1 word2 word0 (fromWords64 [0x6739c6318bdf17b,0xdef7c62f7c5ef7bd,0xf15bd6b7bd6b7b5a,0xd6ad6d6b56b5ad29,0x5a5294a4a539ce52]) 12 0 word83 h ph r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sameMonoAnd0 (h ph : Nat) : monoSeedTest seedAnd0 h ph = monoSearchAnd0 h ph := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okMonoAllAnd0 : monoSeedTest seedAnd0 allBits 1 = false := by
  rw [sameMonoAnd0]
  decide +kernel

def seedAnd1 : Seed := .binary false 1 4
def wiresAnd1 : List W := [⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩,⟨word51,word85,0,word85,3⟩]

noncomputable def monoSearchAnd1 (h ph : Nat) := anySub false word1 wiresAnd1 0 (fun r => BinarySearch.startv word1 word2 word0 word53 12 0 word51 h ph r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sameMonoAnd1 (h ph : Nat) : monoSeedTest seedAnd1 h ph = monoSearchAnd1 h ph := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okMonoAllAnd1 : monoSeedTest seedAnd1 allBits 1 = false := by
  rw [sameMonoAnd1]
  decide +kernel

def seedAnd2 : Seed := .binary false 2 5
def wiresAnd2 : List W := [⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩,⟨word86,word87,0,word87,3⟩]

noncomputable def monoSearchAnd2 (h ph : Nat) := anySub false word1 wiresAnd2 0 (fun r => BinarySearch.startv word1 word2 word0 (fromWords64 [0x6318c6317c62f8c,0x5ef8bdef7bdef7bd,0xef6c56b8bd6d7ada,0xd5b5ab5ad6b5a56b,0x4ad694aca339ca73]) 12 0 word86 h ph r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sameMonoAnd2 (h ph : Nat) : monoSeedTest seedAnd2 h ph = monoSearchAnd2 h ph := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okMonoAllAnd2 : monoSeedTest seedAnd2 allBits 1 = false := by
  rw [sameMonoAnd2]
  decide +kernel

def seedAnd3 : Seed := .binary false 5 6
def wiresAnd3 : List W := [⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩,⟨word88,word89,0,word89,3⟩]

noncomputable def monoSearchAnd3 (h ph : Nat) := anySub false word1 wiresAnd3 0 (fun r => BinarySearch.startv word1 word2 word0 (fromWords64 [0x6318c62f7bdef7b,0xdef7bdef7bdef7bd,0xf16c5ad8c5ad8ad6,0xb5ad6b5ad6b5ad6b,0x5ad6b5ac6339ce73]) 12 0 word88 h ph r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sameMonoAnd3 (h ph : Nat) : monoSeedTest seedAnd3 h ph = monoSearchAnd3 h ph := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okMonoAllAnd3 : monoSeedTest seedAnd3 allBits 1 = false := by
  rw [sameMonoAnd3]
  decide +kernel

open BinarySearch.Seeded
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem monoAndCases : ∀ j : Fin 4, ¬ Steps mask target 12 0
    (insert (op false (input (rep j).1) (input (rep j).2)) base) := by
  intro j
  fin_cases j
  · exact monoSeedBound false 0 1 [(allBits,1)] allCovered (by simpa [seedAnd0] using okMonoAllAnd0)
  · exact monoSeedBound false 1 4 [(allBits,1)] allCovered (by simpa [seedAnd1] using okMonoAllAnd1)
  · exact monoSeedBound false 2 5 [(allBits,1)] allCovered (by simpa [seedAnd2] using okMonoAllAnd2)
  · exact monoSeedBound false 5 6 [(allBits,1)] allCovered (by simpa [seedAnd3] using okMonoAllAnd3)

end PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small

namespace PEqualNP.Outside.L_meta_52180.BinarySearch
noncomputable def orderedLook (allowed : List Nat) (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t κ z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (fun s z r => allowed.contains s && ih (Nat.sub k 1) t s z r) κ (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
def FrontExclusions (allowed : List Nat) (R : Nat → Nat) (m T k t : Nat) (S : Finset Nat) : Prop :=
  ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ allowed.contains (op d a b) = true →
    ∀ n, k = n+1 → ¬ Steps m T n t (insert (op d a b) (S : Set Nat))
section
variable {R : Nat → Nat} {P : List Nat} {l m g T : Nat} (X : Ctx P l m g T)
include X
lemma orderedOneSound (allowed : List Nat) (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t κ z : ℕ) (v : List W) (S : Finset ℕ), f k t κ z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveG R m T κ k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → FrontExclusions allowed R m T k' t S → False)
    {k t κ z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveG R m T κ k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (excluded : FrontExclusions allowed R m T k' t S)
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_52180.X → L_meta_52180.X → Bool) → List L_meta_52180.X → Bool,
      nodeO (fun s z r => allowed.contains s && f (k - 1) t s z r) κ (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.live, hmW.mono (C_mono Set.subset_union_right)⟩
  have hcard := hs.rep.card
  rcases front_min hR2 hR hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hκ, hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_biO X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.live hy) hb hl1.live hκ (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 t le_rfl (by simp) (hl1.live.steps.widen fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    have permit : allowed.contains (op d wa.s wb.s) = true := by
      by_contra bad
      apply excluded d wa.s wb.s ha hb' bad k0 rfl
      exact hl1.live.steps.widen fun x hx => by simpa using hb.sub.2.2 hx
    change (allowed.contains (op d wa.s wb.s) && f _ _ _ _ _) = false at hf
    rw [permit, Bool.true_and] at hf
    refine hF _ _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_ ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q u hu hq hs'
      refine hmW (q + 1) u hu (by split_ifs at hq ⊢ <;> omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
    · intro d' x y hx hy bad n hn tail
      apply excluded d' x y hx hy bad (n+1) (by omega)
      refine Steps.bi (d := d) (a := wa.s) (b := wb.s) (Or.inr hb.sub.1) (Or.inr hb.sub.2.1) (tail.widen ?_)
      rintro v (h | h)
      · exact Or.inr (Or.inl h)
      · rcases Finset.mem_insert.mp (hb.sub.2.2 h) with he | he
        · exact Or.inl he
        · exact Or.inr (Or.inr he)
theorem orderedLookSound (allowed : List Nat) (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t κ z : ℕ) (v : List W) (S : Finset ℕ),
    orderedLook allowed l m g K fuel k t κ z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveG R m T κ k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → FrontExclusions allowed R m T k' t S → False := by
  intro fuel
  induction fuel with
  | zero => intro k t κ z v S h; simp [orderedLook] at h
  | succ fuel ih =>
    intro k t κ z v S h hs hcod k' hk hl hmW excluded
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (nodeO (fun s z r => allowed.contains s && orderedLook allowed l m g K fuel (k - 1) t s z r) κ (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.live, hmW.mono (C_mono Set.subset_union_right)⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine orderedOneSound X allowed hR hR2 ih hs hcod hlen hk hl hmW excluded hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52180.X.s e))
end

noncomputable def orderedTop (allowed : List Nat) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO (fun s z r => allowed.contains s && orderedLook allowed l m g K K (Nat.sub k 1) t s z r) 0 (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
section
variable {R : Nat → Nat} {P : List Nat} {l m g T : Nat} (X : Ctx P l m g T)
include X
lemma orderedTopSound (allowed : List Nat) (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, orderedTop allowed l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) (excluded : FrontExclusions allowed R m T k' t S) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO (fun s z r => allowed.contains s && orderedLook allowed l m g K K (k - 1) t s z r) 0 (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO (fun s z r => allowed.contains s && orderedLook allowed l m g K K (k - 1) t s z r) 0 (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, hmW.mono (C_mono Set.subset_union_right)⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine orderedOneSound X allowed hR hR2 (K := K) (f := orderedLook allowed l m g K K) (orderedLookSound X allowed hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl.toG0 hmW excluded hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_52180.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52180.X.s e)) hpb
end
end PEqualNP.Outside.L_meta_52180.BinarySearch

namespace PEqualNP.Outside.L_meta_52180.BinarySearch.Seeded
def mark (ys : List Nat) (m : Nat) (w : W) : W :=
  { w with r := if ys.any (fun y => (y &&& m) == w.s) then 3 else 0 }

lemma mark_rank (ys : List Nat) (Z : Nat) (w : W) : (mark ys (mz Z) w).r = rank ys Z w.s := by
  classical
  simp only [mark,rank,wires,List.any_eq_true,beq_iff_eq]
  simp only [Set.mem_ofPred_eq,eq_comm (a := w.s)]

lemma mark_valid {P T l k t z v S} (ys : List Nat) (m : Nat) (s : StOk P T l k t z v S) :
    StOk P T l k t z (v.map (mark ys m)) S := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [Rep,List.map_map,Function.comp_def,mark] using s.rep
  · intro w mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    have o := s.wok x h
    exact ⟨o.pa,o.pb,o.ec,o.ca,o.cb⟩
  · intro w mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact s.good x h
  · simpa [cnt,List.map_map,Function.comp_def,fl,mark] using s.bud

noncomputable def orderedInitials (xs : List Nat) (must : Nat) (Q : List (Nat × Nat)) (Z K t : Nat) :=
  (avl (PZ Q) (mz Z) xs).sublists.filter fun r =>
    hasP must r && Nat.ble r.length (K+1-t) && ((cov (pos t) (lz Z) r &&& lz Z) == lz Z)

noncomputable def orderedBucket (allowed ys : List Nat) (must : Nat) (Q : List (Nat × Nat)) (Z K t h ph : Nat) (v : List W) :=
  let g := pL (Q.map fun _ => 16)
  let B := pL (Q.map fun e => 16+(K-t-e.2))
  hasP must v && Nat.ble v.length (K+1-t) &&
    child (fun z r => orderedTop allowed (lz Z) (mz Z) g K h ph K t z (r.map (mark ys (mz Z)))) g (fun f => f v) (B-sumc v)
lemma rejectOrderedBuckets (allowed ys : List Nat) {xs : List Nat} {must : Nat} {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (initialGood : ∀ w ∈ xs, Good (lz Z) (w &&& mz Z))
    (initialMust : must = 0 ∨ must ∈ S) (hp : pOk Z Q = true) (hL : L ≤ 16 + t) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (wires xs e.1))) (hSW : (S : Set ℕ) ⊆ wires xs Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : NoShort (mz Z) (tz Z) k t (C (mz Z) (wires xs Z)))
    (subset : wires ys Z ⊆ wires xs Z)
    (excluded : FrontExclusions allowed (rank ys Z) (mz Z) (tz Z) k t S)
    (M : List (Nat × Nat)) (cover : mFull M = true)
    (hchk : ∀ p ∈ M, ∀ v ∈ orderedInitials xs must Q Z (L-1) t, orderedBucket allowed ys must Q Z (L-1) t p.1 p.2 v = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, lower.mono (C_mono hSW)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (projectWires h3 hSW)))
  have htk := hm.size.2
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) xs
  set v := (avl (PZ Q) (mz Z) xs).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) xs) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact initialGood x hx
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP must v = true := hasP_ok (initialMust.imp id fun h => hrep.mem.1 h)
  have maskEq : (cov (pos t) (lz Z) v &&& lz Z) = lz Z := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases he : (lz Z).testBit i with
    | false => simp
    | true =>
      have hc := hcov i he
      simp at hc
      simp [hc]
  have inside : v ∈ orderedInitials xs must Q Z (L-1) t := by
    simp only [orderedInitials,List.mem_filter,List.mem_sublists,Bool.and_eq_true,beq_iff_eq]
    exact ⟨hsub,⟨hhas,hble⟩,maskEq⟩
  change Nat.ble v.length (L-1+1-t) = true at hble
  have computed : ∀ p ∈ M, orderedTop allowed (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L-1) p.1 p.2
      (L-1) t (pL (Q.map fun e => 16+(L-1-t-e.2))-sumc v) (v.map (mark ys (mz Z))) = false := by
    intro p hp
    have h3 := hchk p hp v inside
    simp only [orderedBucket,hhas,hble,Bool.true_and] at h3
    exact child_sound X (f := fun z r => orderedTop allowed (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z (r.map (mark ys (mz Z))))
      (fun h => rfl) hst hm (by omega) h3
  have mc : ∀ w ∈ v.map (mark ys (mz Z)), w.r = rank ys Z w.s := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
    exact mark_rank ys Z a
  refine orderedTopSound X allowed (rank_R ys Z) (rank_R2 ys Z) cover computed
    (mark_valid ys _ hst) mc (by omega) hl ?_ excluded
  apply lower.mono
  apply C_mono
  rw [rank_set]
  exact Set.union_subset subset hSW
lemma frozenBucket {allowed ys : List Nat} {must : Nat} {Q : List (Nat × Nat)}
    {Z K t l m g z H ph : Nat} {r ws : List W} {aa : List Nat}
    (qa : allowed = aa) (ql : lz Z = l) (qm : mz Z = m)
    (qg : pL (Q.map fun _ => 16) = g)
    (qz : pL (Q.map fun e => 16 + (K-t-e.2)) - sumc r = z)
    (qw : r.map (mark ys (mz Z)) = ws)
    (test : ((z &&& g) == g && orderedTop aa l m g K H ph K t z ws) = false) :
    orderedBucket allowed ys must Q Z K t H ph r = false := by
  unfold orderedBucket child
  simp only [st_eq,bR]
  rw [qz,qg,qw,ql,qm,qa]
  by_cases h : (z &&& g) == g
  · rw [h,Bool.true_and] at test
    simp [h,test]
  · have e : Nat.beq (z &&& g) g = false := by
      change ((z &&& g) == g) = false
      cases he : ((z &&& g) == g) <;> simp_all
    simp [e]
end PEqualNP.Outside.L_meta_52180.BinarySearch.Seeded

namespace PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small
open BinarySearch.Seeded
def allowedOrWords (cut : Nat) : List Nat :=
  (((List.finRange 4).filter fun j => cut ≤ j.val).flatMap fun j =>
    (List.finRange 20).map fun i =>
      op true (inputWord (perm i (rep j).1)) (inputWord (perm i (rep j).2))).eraseDups

lemma allowedOrWord (cut : Nat) (j : Fin 4) (i : Fin 20) (hj : cut ≤ j.val) :
    (allowedOrWords cut).contains (op true (inputWord (perm i (rep j).1)) (inputWord (perm i (rep j).2))) = true := by
  rw [List.contains_iff_mem]
  simp only [allowedOrWords,List.mem_eraseDups,List.mem_flatMap,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq,List.mem_map]
  exact ⟨j,hj,i,rfl⟩

def EarlierBinary (cut k t : Nat) : Prop :=
  ∀ d (j : Fin 4), (d = false ∨ j.val < cut) →
    ¬ Steps mask target k t (insert (op d (input (rep j).1) (input (rep j).2)) base)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma earlierDistinct {cut k t} (earlier : EarlierBinary cut k t) (d : Bool) (a b : V)
    (hne : a ≠ b) (bad : ¬ (allowedOrWords cut).contains (op d (inputWord a) (inputWord b)) = true) :
    ¬ Steps (mz 4) (tz 4) k t (insert (op d (inputWord a) (inputWord b)) oldBase) := by
  intro tail
  obtain ⟨i,j,h | h⟩ := coversDistinctPairs a b hne
  · rcases h with ⟨rfl,rfl⟩
    have eligible : d = false ∨ j.val < cut := by
      cases d
      · exact Or.inl rfl
      · exact Or.inr (Nat.lt_of_not_ge fun h => bad (allowedOrWord cut j i h))
    have mapped := mapTail i tail
    rw [rho_op,rowInput,rowInput] at mapped
    exact earlier d j eligible mapped
  · rcases h with ⟨rfl,rfl⟩
    rw [op_comm] at bad
    have eligible : d = false ∨ j.val < cut := by
      cases d
      · exact Or.inl rfl
      · exact Or.inr (Nat.lt_of_not_ge fun h => bad (allowedOrWord cut j i h))
    have mapped := mapTail i tail
    rw [rho_op,rowInput,rowInput,op_comm] at mapped
    exact earlier d j eligible mapped

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma excludedAtSeed {cut k t : Nat} {S : Finset Nat} (f : Bool) (v w : V)
    (subset : (S : Set Nat) ⊆ wires (Seed.binary f v w).sources 4)
    (low : NoShort (mz 4) (tz 4) k t (C (mz 4) (wires (Seed.binary f v w).sources 4)))
    (earlier : EarlierBinary cut k t) :
    BinarySearch.FrontExclusions (allowedOrWords cut) (rank rawP 4) (mz 4) (tz 4) k t S := by
  intro d a b ha hb bad n hn tail
  obtain rfl := hn
  let s := Seed.binary f v w
  have liftS : (S : Set Nat) ⊆ insert (s.word &&& mz 4) oldBase := by
    rw [← sourcesBase]
    exact fun _ h => Or.inl (subset h)
  have raw {x : Nat} (h : rank rawP 4 x ≠ 0) : x ∈ oldBase := by
    have inside : x ∈ {y | rank rawP 4 y ≠ 0} := h
    rw [rank_set] at inside
    obtain ⟨p,hp,rfl⟩ := inside
    exact rawInBase hp 4
  have aa := raw ha
  have bb := raw hb
  have known (h : op d a b ∈ oldBase) : False := by
    apply low n t le_rfl (by simp)
    rw [sourcesBase]
    exact tail.widen (Set.insert_subset (Or.inr h) liftS)
  have moved : Steps (mz 4) (tz 4) (n+1) t (insert (op d a b) oldBase) := by
    refine Steps.bi (d := f) (a := originalWord v &&& mz 4) (b := originalWord w &&& mz 4)
      (Or.inr (rawInBase (rawIn v) 4)) (Or.inr (rawInBase (rawIn w) 4)) ?_
    rw [← maskedOp]
    have larger := tail.widen (Set.insert_subset_insert liftS (a := op d a b))
    rw [Set.insert_comm] at larger
    exact larger
  rcases oldMembers aa with rfl | rfl | ⟨a,rfl⟩
  · exact known (opZeroLeft bb d)
  · exact known (opMaskLeft bb d)
  rcases oldMembers bb with rfl | rfl | ⟨b,rfl⟩
  · exact known (by rw [op_comm]; exact opZeroLeft aa d)
  · exact known (by rw [op_comm]; exact opMaskLeft aa d)
  by_cases same : a = b
  · subst b
    exact known (by rw [op_self]; exact aa)
  exact earlierDistinct earlier d a b same bad moved

lemma rawSubsetSeed (s : Seed) : wires rawP 4 ⊆ wires s.sources 4 := by
  rintro _ ⟨v,hp,rfl⟩
  exact ⟨v,List.mem_cons_of_mem _ hp,rfl⟩

open BinarySearch.Seeded
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem boundOrderedMonoBuckets (cut : Nat) (d : Bool) (a b : V) (earlier : EarlierBinary cut 12 0)
    (M : List (Nat × Nat)) (cover : mFull M = true)
    (tested : ∀ p ∈ M, ∀ v ∈ orderedInitials (Seed.binary d a b).sources ((Seed.binary d a b).word &&& mz 4) (Seed.binary d a b).table 4 12 0,
      orderedBucket (allowedOrWords cut) rawP ((Seed.binary d a b).word &&& mz 4) (Seed.binary d a b).table 4 12 0 p.1 p.2 v = false) :
    ¬ Steps mask target 12 0 (insert (Seed.binary d a b).smallWord base) := by
  let s := Seed.binary d a b
  intro h
  have st := toPacked (s := s) h
  rw [← sourcesBase] at st
  have low : NoShort (mz 4) (tz 4) 12 0 (C (mz 4) (wires s.sources 4)) := by
    rw [sourcesBase]
    intro q u hu hq tail
    obtain rfl : u = 0 := by omega
    have shortQ : q < 12 := by simpa using hq
    exact NewZ4K13T1Bound (q+1) 0 (by decide) (by change q+1 < 13+0; omega) (prependBinary tail)
  obtain ⟨k,t,S,hk,ht,_,hS,hl⟩ := st.liveCount
  obtain rfl : t = 0 := by omega
  have ek : k = 12 := by
    by_contra bad
    exact low k 0 le_rfl (by simp; omega) (hl.steps.widen hS)
  subst k
  have minS : Min Z0 (mz 4) (tz 4) 12 0 S :=
    ⟨hl,low.mono (by rintro x (hx | hc); exact hS hx; exact Or.inr hc)⟩
  have bits : ∀ x ∈ S, x &&& mz 4 = x := by
    intro x hx
    rcases hS hx with ⟨v,_,rfl⟩ | hz | hm
    · rw [Nat.and_assoc,Nat.and_self]
    · rw [hz]; simp
    · rw [show x = mz 4 from hm]; simp
  obtain ⟨nz,nm⟩ := minS.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self])
    (by decide +kernel) (by decide +kernel) bits
  have subset : (S : Set Nat) ⊆ wires s.sources 4 := by
    intro x hx
    rcases hS hx with h | hz | hm
    · exact h
    · exact False.elim (nz (hz ▸ hx))
    · exact False.elim (nm ((show x = mz 4 from hm) ▸ hx))
  have used : s.word &&& mz 4 ∈ S := by
    by_contra absent
    apply NewZ4K13T1Bound 12 0 (by decide) (by decide) (hl.steps.widen ?_)
    intro x hx
    have hm := hS hx
    rw [sourcesBase] at hm
    exact hm.resolve_left (fun eq => absent (eq ▸ hx))
  exact rejectOrderedBuckets (allowedOrWords cut) rawP (L := 13) (goodSources s) (Or.inr used) (tableOk s) (by decide) (by decide)
    (fun e he q u hu => tableSound s e he q u (by change u ≤ 1; omega)) subset hl low (rawSubsetSeed s) (excludedAtSeed d a b subset low earlier) M cover tested

open BinarySearch BinarySearch.Seeded
def frozenMonoOr0Allowed : List Nat := [word32,word90,word91,word92,word93,word30,word54,word55,word56,word57,word28,word37,word38,word39,word40,word41,word42,word43,word44,word45,word26]
def frozenMonoOr0Wires : List W := [⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word32,word58,0,word58,0⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
abbrev frozenMonoOr0Seed := (Seed.binary true 0 1)
abbrev frozenMonoOr0Init := avl (PZ frozenMonoOr0Seed.table) (mz 4) frozenMonoOr0Seed.sources
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frozenMonoOr0Only : orderedInitials frozenMonoOr0Seed.sources (frozenMonoOr0Seed.word &&& mz 4) frozenMonoOr0Seed.table 4 12 0 = [frozenMonoOr0Init] := by rfl

open BinarySearch BinarySearch.Seeded
def frozenMonoOr0Bucket (h ph : Nat) := ((word10 &&& word0) == word0 && orderedTop frozenMonoOr0Allowed word1 word2 word0 12 h ph 12 0 word10 frozenMonoOr0Wires) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frozenMonoOr0BucketBridge (h ph : Nat) (hh : frozenMonoOr0Bucket h ph) : ∀ v ∈ orderedInitials frozenMonoOr0Seed.sources (frozenMonoOr0Seed.word &&& mz 4) frozenMonoOr0Seed.table 4 12 0, orderedBucket (allowedOrWords 0) rawP (frozenMonoOr0Seed.word &&& mz 4) frozenMonoOr0Seed.table 4 12 0 h ph v = false := by
  rw [frozenMonoOr0Only]
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  exact frozenBucket (aa := frozenMonoOr0Allowed) (ws := frozenMonoOr0Wires) (l := word1) (m := word2) (g := word0) (z := word10) rfl rfl rfl rfl rfl rfl hh

open BinarySearch BinarySearch.Seeded
def bandsFrozenOrderedMonoOr0Buckets : List (Nat × Nat) := [(word34,1),(16,0),(64,0),((2^21),0),((2^22),0),((2^24),0),((2^37),0),((2^39),0),(word13,0),(word19,0),(0x400000000000000000,0),((2^75),0),((2^77),0),((2^86),0),((2^88),0),((2^92),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allFrozenOrderedMonoOr0Buckets : ∀ p ∈ bandsFrozenOrderedMonoOr0Buckets, frozenMonoOr0Bucket p.1 p.2 := by
  intro p hp
  simp only [bandsFrozenOrderedMonoOr0Buckets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma =>
    unfold frozenMonoOr0Bucket
    decide +kernel

open BinarySearch.Seeded
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma lowerCertifiedOrderedOr0 : ¬ Steps mask target 12 0 (insert (op true (input 0) (input 1)) base) := by
  refine boundOrderedMonoBuckets 0 true 0 1 ?_ bandsFrozenOrderedMonoOr0Buckets (by decide +kernel) ?_
  swap
  · intro p hp
    exact frozenMonoOr0BucketBridge p.1 p.2 (allFrozenOrderedMonoOr0Buckets p hp)
  intro d i h
  cases d with
  | false => exact monoAndCases i
  | true =>
    have small : i.val < 0 := h.resolve_left (by decide)
    omega

open BinarySearch BinarySearch.Seeded
def frozenMonoOr1Allowed : List Nat := [word30,word54,word55,word56,word57,word28,word37,word38,word39,word40,word41,word42,word43,word44,word45,word26]
def frozenMonoOr1Wires : List W := [⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word30,word59,0,word59,0⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
abbrev frozenMonoOr1Seed := (Seed.binary true 1 4)
abbrev frozenMonoOr1Init := avl (PZ frozenMonoOr1Seed.table) (mz 4) frozenMonoOr1Seed.sources
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frozenMonoOr1Only : orderedInitials frozenMonoOr1Seed.sources (frozenMonoOr1Seed.word &&& mz 4) frozenMonoOr1Seed.table 4 12 0 = [frozenMonoOr1Init] := by rfl

open BinarySearch BinarySearch.Seeded
def frozenMonoOr1Bucket (h ph : Nat) := ((word27 &&& word0) == word0 && orderedTop frozenMonoOr1Allowed word1 word2 word0 12 h ph 12 0 word27 frozenMonoOr1Wires) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frozenMonoOr1BucketBridge (h ph : Nat) (hh : frozenMonoOr1Bucket h ph) : ∀ v ∈ orderedInitials frozenMonoOr1Seed.sources (frozenMonoOr1Seed.word &&& mz 4) frozenMonoOr1Seed.table 4 12 0, orderedBucket (allowedOrWords 1) rawP (frozenMonoOr1Seed.word &&& mz 4) frozenMonoOr1Seed.table 4 12 0 h ph v = false := by
  rw [frozenMonoOr1Only]
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  exact frozenBucket (aa := frozenMonoOr1Allowed) (ws := frozenMonoOr1Wires) (l := word1) (m := word2) (g := word0) (z := word27) rfl rfl rfl rfl rfl rfl hh

open BinarySearch BinarySearch.Seeded
def bandsFrozenOrderedMonoOr1Buckets : List (Nat × Nat) := [(word34,1),(16,0),(64,0),((2^21),0),((2^22),0),((2^24),0),((2^37),0),((2^39),0),(word13,0),(word19,0),(0x400000000000000000,0),((2^75),0),((2^77),0),((2^86),0),((2^88),0),((2^92),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allFrozenOrderedMonoOr1Buckets : ∀ p ∈ bandsFrozenOrderedMonoOr1Buckets, frozenMonoOr1Bucket p.1 p.2 := by
  intro p hp
  simp only [bandsFrozenOrderedMonoOr1Buckets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma =>
    unfold frozenMonoOr1Bucket
    decide +kernel

open BinarySearch.Seeded
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma lowerCertifiedOrderedOr1 : ¬ Steps mask target 12 0 (insert (op true (input 1) (input 4)) base) := by
  refine boundOrderedMonoBuckets 1 true 1 4 ?_ bandsFrozenOrderedMonoOr1Buckets (by decide +kernel) ?_
  swap
  · intro p hp
    exact frozenMonoOr1BucketBridge p.1 p.2 (allFrozenOrderedMonoOr1Buckets p hp)
  intro d i h
  cases d with
  | false => exact monoAndCases i
  | true =>
    have small : i.val < 1 := h.resolve_left (by decide)
    fin_cases i
    · exact lowerCertifiedOrderedOr0
    · norm_num at small
    · norm_num at small
    · norm_num at small

open BinarySearch BinarySearch.Seeded
def frozenMonoOr2Allowed : List Nat := [word28,word37,word38,word39,word40,word41,word42,word43,word44,word45,word26]
def frozenMonoOr2Wires : List W := [⟨word17,word5,0,word5,3⟩,⟨word28,word60,0,word60,0⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
abbrev frozenMonoOr2Seed := projectionSeed
abbrev frozenMonoOr2Init := avl (PZ frozenMonoOr2Seed.table) (mz 4) frozenMonoOr2Seed.sources
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frozenMonoOr2Only : orderedInitials frozenMonoOr2Seed.sources (frozenMonoOr2Seed.word &&& mz 4) frozenMonoOr2Seed.table 4 12 0 = [frozenMonoOr2Init] := by rfl

open BinarySearch BinarySearch.Seeded
def frozenMonoOr2Bucket (h ph : Nat) := ((word79 &&& word0) == word0 && orderedTop frozenMonoOr2Allowed word1 word2 word0 12 h ph 12 0 word79 frozenMonoOr2Wires) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frozenMonoOr2BucketBridge (h ph : Nat) (hh : frozenMonoOr2Bucket h ph) : ∀ v ∈ orderedInitials frozenMonoOr2Seed.sources (frozenMonoOr2Seed.word &&& mz 4) frozenMonoOr2Seed.table 4 12 0, orderedBucket (allowedOrWords 2) rawP (frozenMonoOr2Seed.word &&& mz 4) frozenMonoOr2Seed.table 4 12 0 h ph v = false := by
  rw [frozenMonoOr2Only]
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  exact frozenBucket (aa := frozenMonoOr2Allowed) (ws := frozenMonoOr2Wires) (l := word1) (m := word2) (g := word0) (z := word79) rfl rfl rfl rfl rfl rfl hh

open BinarySearch BinarySearch.Seeded
def bandsFrozenOrderedMonoOr2Buckets : List (Nat × Nat) := [(word34,1),(16,0),(64,0),((2^21),0),((2^22),0),((2^24),0),((2^37),0),((2^39),0),(word13,0),(word19,0),(0x400000000000000000,0),((2^75),0),((2^77),0),((2^86),0),((2^88),0),((2^92),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allFrozenOrderedMonoOr2Buckets : ∀ p ∈ bandsFrozenOrderedMonoOr2Buckets, frozenMonoOr2Bucket p.1 p.2 := by
  intro p hp
  simp only [bandsFrozenOrderedMonoOr2Buckets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma =>
    unfold frozenMonoOr2Bucket
    decide +kernel

open BinarySearch.Seeded
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma lowerCertifiedOrderedOr2 : ¬ Steps mask target 12 0 (insert (op true (input 2) (input 5)) base) := by
  refine boundOrderedMonoBuckets 2 true 2 5 ?_ bandsFrozenOrderedMonoOr2Buckets (by decide +kernel) ?_
  swap
  · intro p hp
    exact frozenMonoOr2BucketBridge p.1 p.2 (allFrozenOrderedMonoOr2Buckets p hp)
  intro d i h
  cases d with
  | false => exact monoAndCases i
  | true =>
    have small : i.val < 2 := h.resolve_left (by decide)
    fin_cases i
    · exact lowerCertifiedOrderedOr0
    · exact lowerCertifiedOrderedOr1
    · norm_num at small
    · norm_num at small

open BinarySearch BinarySearch.Seeded
def frozenMonoOr3Allowed : List Nat := [word26]
def frozenMonoOr3Wires : List W := [⟨word26,word61,0,word61,0⟩,⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
abbrev frozenMonoOr3Seed := (Seed.binary true 5 6)
abbrev frozenMonoOr3Init := avl (PZ frozenMonoOr3Seed.table) (mz 4) frozenMonoOr3Seed.sources
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frozenMonoOr3Only : orderedInitials frozenMonoOr3Seed.sources (frozenMonoOr3Seed.word &&& mz 4) frozenMonoOr3Seed.table 4 12 0 = [frozenMonoOr3Init] := by rfl

open BinarySearch BinarySearch.Seeded
def frozenMonoOr3Bucket (h ph : Nat) := ((word33 &&& word0) == word0 && orderedTop frozenMonoOr3Allowed word1 word2 word0 12 h ph 12 0 word33 frozenMonoOr3Wires) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma frozenMonoOr3BucketBridge (h ph : Nat) (hh : frozenMonoOr3Bucket h ph) : ∀ v ∈ orderedInitials frozenMonoOr3Seed.sources (frozenMonoOr3Seed.word &&& mz 4) frozenMonoOr3Seed.table 4 12 0, orderedBucket (allowedOrWords 3) rawP (frozenMonoOr3Seed.word &&& mz 4) frozenMonoOr3Seed.table 4 12 0 h ph v = false := by
  rw [frozenMonoOr3Only]
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  exact frozenBucket (aa := frozenMonoOr3Allowed) (ws := frozenMonoOr3Wires) (l := word1) (m := word2) (g := word0) (z := word33) rfl rfl rfl rfl rfl rfl hh

open BinarySearch BinarySearch.Seeded
def bandsFrozenOrderedMonoOr3Buckets : List (Nat × Nat) := [((2^97-1),1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allFrozenOrderedMonoOr3Buckets : ∀ p ∈ bandsFrozenOrderedMonoOr3Buckets, frozenMonoOr3Bucket p.1 p.2 := by
  intro p hp
  simp only [bandsFrozenOrderedMonoOr3Buckets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl <;> as_aux_lemma =>
    unfold frozenMonoOr3Bucket
    decide +kernel

open BinarySearch.Seeded
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma lowerCertifiedOrderedOr3 : ¬ Steps mask target 12 0 (insert (op true (input 5) (input 6)) base) := by
  refine boundOrderedMonoBuckets 3 true 5 6 ?_ bandsFrozenOrderedMonoOr3Buckets (by decide +kernel) ?_
  swap
  · intro p hp
    exact frozenMonoOr3BucketBridge p.1 p.2 (allFrozenOrderedMonoOr3Buckets p hp)
  intro d i h
  cases d with
  | false => exact monoAndCases i
  | true =>
    have small : i.val < 3 := h.resolve_left (by decide)
    fin_cases i
    · exact lowerCertifiedOrderedOr0
    · exact lowerCertifiedOrderedOr1
    · exact lowerCertifiedOrderedOr2
    · norm_num at small

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem orderedMonotoneGrade : HasGrade 0 (4,14) := by
  apply monoFirstGatesBound
  intro d j
  cases d with
  | false => exact monoAndCases j
  | true =>
    fin_cases j
    · exact lowerCertifiedOrderedOr0
    · exact lowerCertifiedOrderedOr1
    · exact lowerCertifiedOrderedOr2
    · exact lowerCertifiedOrderedOr3

end PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small

namespace PEqualNP.Outside.L_meta_52180.SevenCertificate.Restriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def isNotOp (g : Gate) : Bool := match g.op with | .not => true | _ => false
lemma isNotOp_eq_true (g : Gate) : isNotOp g = true ↔ g.op = GateOp.not := by
  cases g with | mk op ins => cases op <;> simp [isNotOp]
lemma countP_not_le_one (gs : List Gate)
    (huniq : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j) :
    gs.countP isNotOp ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.countP_cons]
    by_cases hgn : g.op = GateOp.not
    · have hrest : gs.countP isNotOp = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hx
        intro hxn
        have heq := huniq ⟨0, by simp⟩ ⟨idx.val + 1, by simp [idx.isLt]⟩ hgn ((isNotOp_eq_true _).1 hxn)
        simp at heq
      simp [(isNotOp_eq_true g).2 hgn, hrest]
    · have hle := ih (fun i j hi hj => by
        have heq := huniq ⟨i.val + 1, by simp [i.isLt]⟩ ⟨j.val + 1, by simp [j.isLt]⟩ hi hj
        exact Fin.ext (by simpa using congrArg Fin.val heq))
      have hgnf : isNotOp g = false := Bool.eq_false_iff.2 fun h => hgn ((isNotOp_eq_true g).1 h)
      simp [hgnf, hle]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

open PEqualNP.CircuitLowerBounds

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

abbrev Stat := Sum Bool ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, Stat.Valid w.length s) :
    Stat.Valid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    Stat.val (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, Stat.Valid m s → Stat.Valid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, Stat.Valid w.length s →
    Stat.val (w ++ t) s = Stat.val w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    Stat.Valid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    Stat.val (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show Stat.Valid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

def opCount (test : GateOp → Bool) (gs : List Gate) : ℕ :=
  gs.countP (fun g => test g.op)

lemma simplify_same_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

lemma opCount_append (test : GateOp → Bool) (gs hs : List Gate) :
    opCount test (gs ++ hs) = opCount test gs + opCount test hs := by
  simp [opCount]

lemma opCount_cons (test : GateOp → Bool) (g : Gate) (gs : List Gate) :
    opCount test (g :: gs) = opCount test gs + (if test g.op then 1 else 0) := by
  by_cases h : test g.op <;> simp [opCount, h]

lemma simplify_opCount_le (test : GateOp → Bool) (op : GateOp) (m : ℕ) (ins : List Stat) :
    opCount test (simplify op m ins).1.toList ≤ (if test op then 1 else 0) := by
  cases h : (simplify op m ins).1 with
  | none => simp [opCount]
  | some g =>
    have hg : g ∈ (simplify op m ins).1 := by simp [h]
    have he := simplify_same_op op m ins g hg
    simp [h, opCount_cons, opCount, he]

lemma elim_opCount_le (test : GateOp → Bool) (n : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate,
      opCount test (elim n gs acc).2 ≤ opCount test acc.2 + opCount test gs := by
  induction gs with
  | nil => intro acc; simp [elim, opCount]
  | cons g gs ih =>
    intro acc
    change opCount test (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep, opCount_append, opCount_cons]
    have hb := simplify_opCount_le test g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    omega

def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, Stat.Valid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

end CircuitProof
namespace Restrict

open CircuitProof

theorem elim_snoc (n : ℕ) (A : List Gate) (g : Gate) (acc : List Stat × List Gate) :
    elim n (A ++ [g]) acc = elimStep n (elim n A acc) g := by
  simp [elim, List.foldl_append]

theorem elim_stats_length (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]
    simp [elimStep]
    omega

theorem inv_start {n n' : ℕ} (s0 : Fin n → Stat) (hv : ∀ i, Stat.Valid n' (s0 i))
    (y : Fin n' → Bool) :
    Inv n' (List.ofFn y) (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) (List.ofFn s0, []) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hlt : i < n
  · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
      getD_ofFn n s0 _ ⟨i, hlt⟩
    have h2 : (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)).getD i false
        = Stat.val (List.ofFn y) (s0 ⟨i, hlt⟩) :=
      getD_ofFn n (fun i => Stat.val (List.ofFn y) (s0 i)) _ ⟨i, hlt⟩
    show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [h1, h2]
    exact ⟨by simpa using hv ⟨i, hlt⟩, rfl⟩
  · show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem restrict_sem {n n' : ℕ} (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) :
    CleanL n' (elim n' gs (List.ofFn s0, [])).2 ∧
    ∀ (y : Fin n' → Bool) (o : ℕ),
      Stat.val (wiresFrom (elim n' gs (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' gs (List.ofFn s0, [])).1.getD o (Sum.inl false)) =
      (wiresFrom gs (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i))).getD o false := by
  constructor
  · exact clean_elim n' (List.ofFn fun _ : Fin n' => false) (by simp) gs _ _ hok
      (inv_start s0 hv _) (by intro p g hp; simp at hp)
  · intro y o
    exact ((inv_elim n' (List.ofFn y) (by simp) gs _ _ hok (inv_start s0 hv y)).2 o).2

theorem clean_fan (n : ℕ) (gs : List Gate) (o : ℕ) (h : CleanL n gs) : FanInTwo ⟨gs, o⟩ := by
  intro g hg
  exact (clean_nok n gs h g hg).1

theorem elim_count_marked (n : ℕ) (A B : List Gate) (g : Gate) (acc : List Stat × List Gate)
    (hg : isNotGate g.op = false)
    (hnone : (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1 = none) :
    nonNotCount (elim n (A ++ g :: B) acc).2 + 1 ≤ nonNotCount acc.2 + nonNotCount (A ++ g :: B) := by
  have h1 : elim n (A ++ g :: B) acc = elim n B (elimStep n (elim n A acc) g) := by
    simp [elim, List.foldl_append]
  have h2 := elim_nonNotCount n B (elimStep n (elim n A acc) g)
  have h3 := elim_nonNotCount n A acc
  have h4 : nonNotCount (elimStep n (elim n A acc) g).2 = nonNotCount (elim n A acc).2 := by
    show nonNotCount ((elim n A acc).2 ++ (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1.toList) = _
    rw [hnone]
    simp
  have h5 : nonNotCount (A ++ g :: B) = nonNotCount A + nonNotCount B + 1 := by
    simp [nonNotCount, List.countP_append, List.countP_cons, hg]
    omega
  rw [h1, h5]
  omega

theorem simplify_binary_some (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (m : ℕ)
    (ins : List Stat) (h : (simplify op m ins).1 ≠ none) :
    ∃ a b, ins = [Sum.inr a, Sum.inr b] := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpAnd] at h ⊢
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpOr] at h ⊢

theorem simplify_not_inr (m : ℕ) (ins : List Stat) (k : ℕ)
    (h : (simplify GateOp.not m ins).2 = Sum.inr k) : ∃ a rest, ins = Sum.inr a :: rest := by
  rcases ins with _ | ⟨a, l⟩
  · simp [simplify, simpNot] at h
  · cases a with
    | inl c => simp [simplify, simpNot] at h
    | inr a => exact ⟨a, l, rfl⟩

theorem restrict_drop {n : ℕ} (C : Circuit) (hfan : FanInTwo C) (p : Fin n)
    (f : (Fin n → Bool) → Bool) (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (hnc : ∃ x y : Fin n → Bool,
      f (Function.update x p false) ≠ f (Function.update y p false)) :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates + 1 ≤ nonNotCount C.gates ∧
      ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = f (Function.update x p false) := by
  classical
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  let s0 : Fin n → Stat := fun i => if i = p then Sum.inl false else Sum.inr i.val
  have s0p : ∀ i : Fin n, i = p → s0 i = Sum.inl false := fun i h => if_pos h
  have s0n : ∀ i : Fin n, i ≠ p → s0 i = Sum.inr i.val := fun i h => if_neg h
  have hv : ∀ i, Stat.Valid n (s0 i) := by
    intro i
    by_cases h : i = p
    · rw [s0p i h]; trivial
    · rw [s0n i h]; exact i.isLt
  have hold : ∀ y : Fin n → Bool,
      (fun i => Stat.val (List.ofFn y) (s0 i)) = Function.update y p false := by
    intro y
    funext i
    by_cases h : i = p
    · rw [s0p i h, h, Function.update_self]; rfl
    · rw [s0n i h, Function.update_of_ne h]
      exact getD_ofFn n y false i
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n → Bool,
      Stat.val (wiresFrom (elim n C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false))
        = f (Function.update y p false) := by
    intro y
    rw [hsem y C.output, hold y, ← he]
    rfl
  cases hst : (elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr jo =>
    refine ⟨⟨(elim n C.gates (List.ofFn s0, [])).2, jo⟩, clean_fan n _ jo hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n C.gates (List.ofFn s0, [])
    swap
    · intro y
      have h := hval y
      rw [hst] at h
      exact h
    · by_cases hstrict : ∃ A g B, C.gates = A ++ g :: B ∧ isNotGate g.op = false ∧
          (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
            (g.inputs.map fun i => (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).1
              = none
      · obtain ⟨A, g, B, hsplit, hg, hnone⟩ := hstrict
        have hc := elim_count_marked n A B g (List.ofFn s0, []) hg hnone
        rw [← hsplit] at hc
        have hz : nonNotCount (([] : List Gate)) = 0 := rfl
        show nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1 ≤ nonNotCount C.gates
        have hc' : nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1
            ≤ nonNotCount ([] : List Gate) + nonNotCount C.gates := hc
        omega
      · exfalso
        push_neg at hstrict
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have key : ∀ A B, C.gates = A ++ B → ∀ i k,
            (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false) = Sum.inr k →
            (wiresFrom A (List.ofFn (Function.update x p true))).getD i false
              = (wiresFrom A (List.ofFn (Function.update x p false))).getD i false := by
          intro A
          induction A using List.reverseRecOn with
          | nil =>
            intro B _ i k hik
            have hik0 : (List.ofFn s0).getD i (Sum.inl false) = Sum.inr k := hik
            show (List.ofFn (Function.update x p true)).getD i false
              = (List.ofFn (Function.update x p false)).getD i false
            by_cases hlt : i < n
            · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
                getD_ofFn n s0 _ ⟨i, hlt⟩
              have hne : (⟨i, hlt⟩ : Fin n) ≠ p := by
                intro h
                rw [h1, s0p _ h] at hik0
                cases hik0
              have e1 : (List.ofFn (Function.update x p true)).getD i false
                  = Function.update x p true ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              have e2 : (List.ofFn (Function.update x p false)).getD i false
                  = Function.update x p false ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              rw [e1, e2, Function.update_of_ne hne, Function.update_of_ne hne]
            · exfalso
              rw [List.getD_eq_default _ _ (by simp; omega)] at hik0
              cases hik0
          | append_singleton A g ih =>
            intro B hsplit i k hik
            have hsplit' : C.gates = A ++ g :: B := by rw [hsplit]; simp
            have ihA := ih (g :: B) hsplit'
            have hgok : Ok g := hok g (by rw [hsplit']; simp)
            have hlen : (elim n A (List.ofFn s0, [])).1.length = n + A.length := by
              rw [elim_stats_length]; simp
            have hw : ∀ X : List Bool, wiresFrom (A ++ [g]) X = wiresFrom A X ++
                [g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false)] := by
              intro X; rw [wiresFrom_append]; rfl
            have hwl : ∀ X : List Bool, X.length = n →
                (wiresFrom A X).length = n + A.length := by
              intro X hX; rw [length_wiresFrom, hX]
            rw [elim_snoc] at hik
            have hik1 : ((elim n A (List.ofFn s0, [])).1 ++
                [(simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2]).getD i
                  (Sum.inl false) = Sum.inr k := hik
            rw [hw, hw]
            by_cases hi : i = n + A.length
            · have hik2 : (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2 = Sum.inr k := by
                rw [hi, ← hlen, getD_snoc_eq] at hik1
                exact hik1
              have e1 : ∀ X : List Bool, X.length = n →
                  (wiresFrom A X ++ [g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A X).getD i false)]).getD i false
                  = g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false) := by
                intro X hX
                rw [hi, ← hwl X hX, getD_snoc_eq]
              rw [e1 _ (by simp), e1 _ (by simp)]
              have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hgok.1
              have binary : (g.op = GateOp.and ∨ g.op = GateOp.or) →
                  g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p true))).getD i false)
                  = g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p false))).getD i false) := by
                intro hb
                have hnn : isNotGate g.op = false := by
                  rcases hb with h | h <;> rw [h] <;> rfl
                have hemit := hstrict A g B hsplit' hnn
                obtain ⟨a, b, hins⟩ := simplify_binary_some g.op hb _ _ hemit
                rcases hgi : g.inputs with _ | ⟨u, _ | ⟨v, _ | ⟨c, l⟩⟩⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hins
                  have hu := ihA u a hins.1
                  have hv' := ihA v b hins.2
                  simp only [List.map_cons, List.map_nil, hu, hv']
                · rw [hgi] at hins; simp at hins
              rcases hop with hop | hop | hop
              · exact binary (Or.inl hop)
              · exact binary (Or.inr hop)
              · rw [hop] at hik2
                obtain ⟨a, rest, hins⟩ := simplify_not_inr _ _ _ hik2
                rcases hgi : g.inputs with _ | ⟨u, l⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.cons.injEq] at hins
                  have hu := ihA u a hins.1
                  rw [hop]
                  simp only [GateOp.eval, List.map_cons, List.headD_cons, hu]
            · rw [getD_snoc_ne _ _ _ _ (by rw [hlen]; exact hi)] at hik1
              rw [getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi),
                getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi)]
              exact ihA i k hik1
        have hfin := key C.gates [] (by simp) C.output jo hst
        rw [← he, ← he]
        exact hfin

end Restrict

open CircuitProof Restrict

end PEqualNP.Outside.L_meta_52180.SevenCertificate.Restriction

namespace PEqualNP.Outside.L_meta_52180.SevenCertificate
variable {R : ℕ → ℕ}
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
end proj
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
end cov
section rect
variable {N m T : ℕ}
end rect
section chrom
variable {N m T : ℕ}
end chrom
noncomputable section core
end core
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
noncomputable section
end
noncomputable section
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
end sound
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
end circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

end PEqualNP.Outside.L_meta_52180.SevenCertificate

namespace PEqualNP.Outside.L_meta_52180
def CC : List PEqualNP.CircuitLowerBounds.Gate := [⟨.or, [3, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [16, 3]⟩, ⟨.or, [17, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [21, 15]⟩, ⟨.or, [22, 20]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma witness_correct : ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨CC, 23⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by decide +kernel
lemma fromSixteen : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), 16 ≤ gates.length → (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o size _ _ _
  exact ⟨CC, 23, by simp [CC], size, witness_correct⟩

lemma NewZ4K13T0Bound : HasGrade 0 (4,14) := PinnedFirstGateOrbits.Small.orderedMonotoneGrade
end PEqualNP.Outside.L_meta_52180

namespace PEqualNP.Outside.L_meta_52180.Semantic
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 3 0) ||| (rawP.getD 0 0 &&& rawP.getD 4 0) ||| (rawP.getD 1 0 &&& rawP.getD 4 0) ||| (rawP.getD 1 0 &&& rawP.getD 5 0) ||| (rawP.getD 2 0 &&& rawP.getD 5 0) ||| (rawP.getD 3 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 6 0) ||| (rawP.getD 1 0 &&& rawP.getD 6 0) ||| (rawP.getD 3 0 &&& rawP.getD 6 0) ||| (rawP.getD 4 0 &&& rawP.getD 6 0) ||| (rawP.getD 5 0 &&& rawP.getD 6 0) ||| (rawP.getD 0 0 &&& rawP.getD 7 0) ||| (rawP.getD 1 0 &&& rawP.getD 7 0) ||| (rawP.getD 2 0 &&& rawP.getD 7 0) ||| (rawP.getD 3 0 &&& rawP.getD 7 0) ||| (rawP.getD 4 0 &&& rawP.getD 7 0) ||| (rawP.getD 5 0 &&& rawP.getD 7 0) ||| (rawP.getD 6 0 &&& rawP.getD 7 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 4 = tz 4 := by decide +kernel
lemma rawP_len : rawP.length = 8 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 8 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 8 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
lemma dec_f : ∀ x : Fin 8 → Bool, decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) = f x := by decide +kernel

open SevenCertificate.Restriction
lemma countedExecution (m T : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    Steps m T gs.length (gs.countP isNotOp) S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i,rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have rd := fun i => getD_mem hw h0 i
    have go := ih (w ++ [gv m w g]) (insert (gv m w g) S) (fun x hx => by
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inr (hw x hx)
      · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) (fun x hx => hg x (List.mem_cons_of_mem _ hx)) hT
    have bstep (d : Bool) (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (e : op d a b = gv m w g) :
        Steps m T (gs.length + 1) (gs.countP isNotOp) S :=
      Steps.bi ha hb (e.symm ▸ go)
    have ustep (a : ℕ) (ha : a ∈ S) (e : a ^^^ m = gv m w g) :
        Steps m T (gs.length + 1) (gs.countP isNotOp + 1) S :=
      Steps.un ha (e.symm ▸ go)
    obtain ⟨hop,_⟩ := hg g List.mem_cons_self
    obtain ⟨o,l⟩ := g
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · simp only [List.length_cons,List.countP_cons,isNotOp,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      match l with
      | [] => exact bstep false m m hm hm (by simp [op,gv])
      | [i] => exact bstep false _ _ (rd i) (rd i) (by simp [op,gv])
      | i :: j :: _ => exact bstep false _ _ (rd i) (rd j) rfl
    · simp only [List.length_cons,List.countP_cons,isNotOp,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      match l with
      | [] => exact bstep true 0 0 h0 h0 (by simp [op,gv])
      | [i] => exact bstep true _ _ (rd i) (rd i) (by simp [op,gv])
      | i :: j :: _ => exact bstep true _ _ (rd i) (rd j) rfl
    · simp only [List.length_cons,List.countP_cons,isNotOp,↓reduceIte]
      match l with
      | [] => exact ustep 0 h0 (by simp [gv])
      | i :: _ => exact ustep _ (rd i) rfl

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SevenCertificate.Restriction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pinnedSteps (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 8 → Bool, y 2 = false → D.eval (List.ofFn y) = f y) :
    Steps (mz 4) (tz 4) D.gates.length (D.gates.countP isNotOp) (C (mz 4) (WZ [] 4)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 8 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 4)
  have hinit_sub : ∀ x ∈ init, x &&& mz 4 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 4) (WZ [] 4) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 4).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 4) gates init).getD out 0 = tz 4 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 4) gates init, x &&& mz 4 = x := ex_sub (mz 4) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 4 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 4).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 4) hk gates init hD, hinit_bits k hk]
      have zero : rawP.getD 2 0 &&& mz 4 = 0 := by decide +kernel
      have bits := congrArg (fun s : ℕ => s.testBit k) zero
      have atTwo : (row k) 2 = false := by
        change (rawP.getD 2 0).testBit k = false
        simpa only [Nat.testBit_and,hk,Bool.and_true,Nat.zero_testBit] using bits
      have h := hf (row k) atTwo
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact countedExecution (mz 4) (tz 4) gates init (C (mz 4) (WZ [] 4))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SevenCertificate.Restriction SevenCertificate.Restriction.CircuitProof SevenCertificate.Restriction.Restrict
def current (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

lemma countsAdd (gs : List Gate) : gs.countP isNotOp + nonNotCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold nonNotCount at *
    obtain ⟨op,ins⟩ := g
    cases op <;> simp [List.countP_cons,isNotOp,isNotGate] at * <;> omega

lemma pinCost (bound : HasGrade 1 (4,14)) (D : Circuit) (fan : FanInTwo D)
    (one : D.gates.countP isNotOp ≤ 1)
    (correct : ∀ y : Fin 8 → Bool, y 2 = false → D.eval (List.ofFn y) = f y) :
    14 ≤ nonNotCount D.gates := by
  have steps := pinnedSteps D fan correct
  have count := countsAdd D.gates
  by_contra! small
  apply bound D.gates.length (D.gates.countP isNotOp) one _ steps
  change D.gates.length < 14 + D.gates.countP isNotOp
  omega
theorem largerFloor (bound : HasGrade 1 (4,14)) (C : Circuit) (fan : FanInTwo C)
    (one : C.gates.countP isNotOp ≤ 1)
    (correct : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = current x) :
    15 ≤ nonNotCount C.gates := by
  have dep : ∃ x : Fin 8 → Bool, current (Function.update x 2 true) ≠ current (Function.update x 2 false) :=
    ⟨fun i => decide (i = 7), by decide +kernel⟩
  have nc : ∃ x y : Fin 8 → Bool, current (Function.update x 2 false) ≠ current (Function.update y 2 false) :=
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  obtain ⟨D, fd, nd, bd, cd⟩ := restrict_drop C fan 2 current correct dep nc
  have same : (fun g : Gate => isNotGate g.op) = isNotOp := by
    funext g
    cases g with | mk op ins => cases op <;> rfl
  unfold opCount at nd
  rw [same] at nd
  apply Nat.le_trans _ bd
  apply Nat.add_le_add_right _ 1
  apply pinCost bound D fd (nd.trans one)
  intro y hy
  have sameY : Function.update y 2 false = y := by rw [← hy, Function.update_eq_self]
  exact ((cd y).trans (congrArg current sameY)).trans (dec_f y)

theorem totalLower (bound : HasGrade 1 (4,14)) (gs : List Gate) (o : ℕ) (fan : FanInTwo ⟨gs,o⟩)
    (one : gs.countP isNotOp ≤ 1) (neg : ∃ g ∈ gs, g.op = .not)
    (correct : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = current x) : 16 ≤ gs.length := by
  have low := largerFloor bound ⟨gs,o⟩ fan one correct
  change 15 ≤ nonNotCount gs at low
  obtain ⟨g,hg,eq⟩ := neg
  have lt : nonNotCount gs < gs.length := by
    unfold nonNotCount
    rw [List.countP_eq_length_filter]
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨g,hg,by simp [eq,isNotGate]⟩
  omega
theorem finishFromPinned (bound : HasGrade 1 (4,14)) : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o legal one computes
  by_cases neg : ∃ g ∈ gs, g.op = .not
  · have fan : FanInTwo ⟨gs,o⟩ := fun t ht => ⟨(legal t ht).1,(legal t ht).2⟩
    have size := totalLower bound gs o fan (countP_not_le_one gs one) neg computes
    exact PEqualNP.Outside.L_meta_52180.fromSixteen gs o size legal one computes
  · refine ⟨gs,o,?_,le_rfl,computes⟩
    intro g hg
    obtain ⟨op,cap⟩ := legal g hg
    exact ⟨op.imp_right (fun h => h.resolve_right (fun eq => neg ⟨g,hg,eq⟩)),cap⟩

end PEqualNP.Outside.L_meta_52180.Semantic

namespace PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small
def vertexRep : Fin 2 → V := ![0,5]

theorem coversVertices : ∀ v : V, ∃ (i : Fin 20) (j : Fin 2), perm i (vertexRep j) = v := by
  decide +kernel

theorem unaryRepresentatives {k u : Nat}
    (h : ∀ j : Fin 2, ¬ Steps mask target k u (insert (input (vertexRep j) ^^^ mask) base)) :
    ∀ v : V, ¬ Steps (mz 4) (tz 4) k u (insert (inputWord v ^^^ mz 4) oldBase) := by
  intro v tail
  obtain ⟨i,j,rfl⟩ := coversVertices v
  have mapped := mapTail i tail
  rw [rho_xor,rowMask,rowInput] at mapped
  exact h j mapped

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem tenCasesGiveGrade
    (bin : ∀ (d : Bool) (j : Fin 4), ¬ Steps mask target 13 1
      (insert (op d (input (rep j).1) (input (rep j).2)) base))
    (neg : ∀ j : Fin 2, ¬ Steps mask target 13 0 (insert (input (vertexRep j) ^^^ mask) base)) :
    HasGrade 1 (4,14) := by
  intro q u hu hq steps
  change q < 14 + u at hq
  by_cases none : u = 0
  · subst u
    exact NewZ4K13T0Bound q 0 le_rfl hq steps
  have one : u = 1 := by omega
  subst u
  by_cases short : q < 14
  · exact NewZ4K13T1Bound q 1 le_rfl short steps
  have qt : q = 14 := by omega
  subst q
  have redundant {x : Nat} (hx : x ∈ oldBase) {n : Nat}
      (s : Steps (mz 4) (tz 4) 13 n (insert x oldBase)) :
      Steps (mz 4) (tz 4) 13 n oldBase := by
    exact s.widen (Set.insert_subset hx Set.Subset.rfl)
  cases steps with
  | un ha tail =>
    rcases oldMembers ha with rfl | rfl | ⟨v,rfl⟩
    · exact NewZ4K13T0Bound 13 0 le_rfl (by decide) (redundant (by simp [C]) tail)
    · exact NewZ4K13T0Bound 13 0 le_rfl (by decide) (redundant (by simp [C]) tail)
    · exact unaryRepresentatives neg v tail
  | @bi _ _ _ d a b ha hb tail =>
    have clash (known : op d a b ∈ oldBase) : False :=
      NewZ4K13T1Bound 13 1 le_rfl (by decide) (redundant known tail)
    rcases oldMembers ha with rfl | rfl | ⟨v,rfl⟩
    · exact clash (opZeroLeft hb d)
    · exact clash (opMaskLeft hb d)
    rcases oldMembers hb with rfl | rfl | ⟨w,rfl⟩
    · exact clash (by rw [op_comm]; exact opZeroLeft ha d)
    · exact clash (by rw [op_comm]; exact opMaskLeft ha d)
    by_cases e : v = w
    · subst w
      exact clash (by rw [op_self]; exact ha)
    exact binaryRepresentatives d (bin d) v w e tail

open BinarySearch.Seeded
noncomputable def Seed.test (s : Seed) (h phase : Nat) : Bool :=
  BinarySearch.Seeded.check s.sources (s.word &&& mz 4) s.table 4 13 s.nots h phase

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
lemma acceptedAnd0 : Seed.test (.binary false 0 1) allBits 1 = false := by decide +kernel

open BinarySearch.Seeded
lemma noShortTail (s : Seed) : NoShort (mz 4) (tz 4) 13 s.nots
    (C (mz 4) (wires s.sources 4)) := by
  rw [sourcesBase]
  intro q u hu hk st
  cases s with
  | negative a =>
    change u ≤ 0 at hu
    change q + 0 < 13 + u + (if u < 0 then 1 else 0) at hk
    simp at hk
    exact NewZ4K13T1Bound _ _ (by omega) (by change q+1 < 13+(u+1); omega)
      (prependUnary (by simp) st)
  | binary d a b =>
    change u ≤ 1 at hu
    change q + 1 < 13 + u + (if u < 1 then 1 else 0) at hk
    by_cases h : u = 0
    · subst u
      norm_num at hk
      exact NewZ4K13T0Bound _ 0 le_rfl (by change q+1 < 14+0; omega) (prependBinary st)
    · exact NewZ4K13T1Bound _ u hu (by change q+1 < 13+u; split_ifs at hk <;> omega) (prependBinary st)

open BinarySearch.Seeded
theorem checkedSeed (s : Seed) (M : List (Nat × Nat))
    (cover : mFull M = true) (tests : ∀ p ∈ M, s.test p.1 p.2 = false) :
    ¬ Steps mask target 13 s.nots (insert s.smallWord base) := by
  intro small
  have packed := toPacked small
  rw [← sourcesBase] at packed
  obtain ⟨k,t,S,hk,ht,hcounts,hS,hl⟩ := packed.liveCount
  have low := noShortTail s
  have budget : s.nots ≤ 1 := by cases s <;> simp [Seed.nots]
  have exactK : k = 13 := by
    by_contra h
    apply low k t ht _ (hl.steps.widen hS)
    split_ifs <;> omega
  subst k
  have exactT : t = s.nots := by omega
  subst t
  have minS : Min Z0 (mz 4) (tz 4) 13 s.nots S :=
    ⟨hl,low.mono (by rintro x (hx | hc); exact hS hx; exact Or.inr hc)⟩
  have bits : ∀ x ∈ S, x &&& mz 4 = x := by
    intro x hx
    rcases hS hx with ⟨v,_,rfl⟩ | hz | hm
    · rw [Nat.and_assoc,Nat.and_self]
    · rw [hz]; simp
    · rw [show x = mz 4 from hm]; simp
  have nz : tz 4 ≠ 0 := by decide +kernel
  have nm : tz 4 ≠ mz 4 := by decide +kernel
  obtain ⟨noZero,noMask⟩ := minS.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) nz nm bits
  have subset : (S : Set Nat) ⊆ wires s.sources 4 := by
    intro x hx
    rcases hS hx with h | hz | hm
    · exact h
    · exact False.elim (noZero (hz ▸ hx))
    · exact False.elim (noMask ((show x = mz 4 from hm) ▸ hx))
  have used : s.word &&& mz 4 ∈ S := by
    by_contra no
    have plain : (S : Set Nat) ⊆ oldBase := by
      intro x hx
      have member := hS hx
      rw [sourcesBase] at member
      exact member.resolve_left (fun e => no (e ▸ hx))
    have candidate := hl.steps.widen plain
    cases s with
    | binary d a b => exact NewZ4K13T1Bound 13 1 le_rfl (by decide) candidate
    | negative a => exact NewZ4K13T0Bound 13 0 le_rfl (by decide) candidate
  exact reject (L := 14) (goodSources s) (Or.inr used) (tableOk s) (by omega) (by decide)
    (tableSound s) subset hl low M cover tests

lemma singleCheck (s : Seed) (test : s.test allBits 1 = false) :
    ¬ Steps mask target 13 s.nots (insert s.smallWord base) :=
  checkedSeed s [(allBits,1)] allCovered (by simpa using test)

noncomputable def testAnd1 (h ph : Nat) := anySub true word1 wiresAnd1 0 (fun r => BinarySearch.startv word1 word2 word0 word53 13 1 word51 h ph r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sameAnd1 (h ph : Nat) : seedAnd1.test h ph = testAnd1 h ph := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R21To22 : seedAnd1.test 6291456 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R24To35 : seedAnd1.test 0x801000000 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R37To39 : seedAnd1.test 0xa000000000 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R44To46 : seedAnd1.test 0x500000000000 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R4To4 : seedAnd1.test 16 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R59To61 : seedAnd1.test word46 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R70To75 : seedAnd1.test word47 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R77To79 : seedAnd1.test word62 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R86To88 : seedAnd1.test word48 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1R92To94 : seedAnd1.test word63 0 = false := by
  rw [sameAnd1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartAnd1Unary : seedAnd1.test word64 1 = false := by
  rw [sameAnd1]
  decide +kernel
end PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small

namespace PEqualNP.Outside.L_meta_52180.SignFront
abbrev PackedWire := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev ProbeKey := Bool × ℕ × ℕ × ℕ × ℕ × List PackedWire
def wireCode (w : W) : PackedWire := (w.s,w.a,w.b,w.c,w.r)
def wireBack (q : PackedWire) : W := ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2⟩
def makeKey (b : Bool) (k t a z : ℕ) (v : List W) : ProbeKey := (b,k,t,a,z,v.map wireCode)
noncomputable def replyKey (l m g fuel : ℕ) (q : ProbeKey) : Bool :=
  let (b,k,t,a,z,v) := q
  bif b then BinarySearch.look1 l m g (fuel+1) fuel k t a z (v.map wireBack)
    else BinarySearch.look l m g (fuel+1) k t z (v.map wireBack)
lemma restoreWires (v : List W) : (v.map wireCode).map wireBack = v := by
  induction v with
  | nil => rfl
  | cons w v ih => cases w; simp only [List.map_cons,ih]; rfl
lemma reply_mk (l m g fuel : ℕ) (b : Bool) (k t a z : ℕ) (v : List W) :
    replyKey l m g fuel (makeKey b k t a z v) =
      bif b then BinarySearch.look1 l m g (fuel+1) fuel k t a z v else BinarySearch.look l m g (fuel+1) k t z v := by
  simp only [replyKey,makeKey,restoreWires]
noncomputable def probeNext (f : ProbeKey → Bool) (l m g k t a z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool)
      (BinarySearch.mv (fun k t z v => f (makeKey false k t 0 z v)) l m g k t z v y) true
      (nodeO (fun s z v => f (makeKey true (Nat.sub k 1) t s z v)) a (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)
lemma probeNext_eq (l m g fuel k t a z : ℕ) (v : List W) :
    probeNext (replyKey l m g fuel) l m g k t a z v =
    BinarySearch.look1 l m g (fuel+1) (fuel+1) k t a z v := by
  simp only [probeNext,reply_mk,Bool.cond_true,Bool.cond_false]
  rfl
def skipDone (f : ProbeKey → Bool) (keys : List ProbeKey) (q : ProbeKey) : Bool :=
  if q ∈ keys then false else f q
lemma skipDone_eq (f : ProbeKey → Bool) (keys : List ProbeKey) (done_ : ∀ q ∈ keys, f q = false) : skipDone f keys = f := by
  funext q
  by_cases h : q ∈ keys <;> simp [skipDone,h,done_ q]

def livePairs : List X → List (X × X)
  | [] => []
  | a :: rest => rest.map (fun b => (a,b)) ++ livePairs rest
def selectedBudgets (sign : Bool) (l e : ℕ) (v : List W) : List ℕ :=
  [0,1].filter fun y => tst sign l e v (fun n => n == y)
def candidateChildren (sign : Bool) (l m g e lower z : ℕ) (v : List W)
    (select : X → X → Bool) : List (ℕ × ℕ × List W) :=
  let xs := mkX sign l (wst sign l v) v
  (livePairs xs).flatMap fun (a,b) =>
    if !(select a b) then [] else
    [false,true].flatMap fun opOr =>
      let da := bif opOr then a.u &&& b.q else (a.u &&& b.s) ^^^ a.u
      let db := bif opOr then b.u &&& a.q else (b.u &&& a.s) ^^^ b.u
      let s := bif opOr then a.s ||| b.s else a.s &&& b.s
      let x := bif opOr then a.w.a &&& b.w.a else a.w.a ||| b.w.a
      let y := bif opOr then a.w.b ||| b.w.b else a.w.b &&& b.w.b
      let c := x ||| y
      let w : W := ⟨s,x,y,c,0⟩
      let n := v.length
      let z0 := z + (a.w.c &&& b.w.c) - c
      if s < lower || s == 0 || s == m || (v.any fun w => w.s == s) || (z0 &&& g) != g then [] else
      if (e < n && (da != 0 || db != 0)) || (e < n+1 && da != 0 && db != 0) then [] else
      (([false,true] : List Bool).flatMap fun ka => ([false,true] : List Bool).filterMap fun kb =>
        if (!ka && da != 0) || (!kb && db != 0) || ((ka || kb) && n > e) || (ka && kb && n+1 > e) then none else
        let zn := z0 - (bif ka then a.w.c else 0) - (bif kb then b.w.c else 0)
        if zn &&& g != g then none else
        let r := (addS w v).filter fun u => (ka || u.s != a.s) && (kb || u.s != b.s)
        some (s,zn,r))
def candidateUnary (m g e z : ℕ) (v : List W) : List (ℕ × ℕ × List W) :=
  v.flatMap fun w =>
    let s := w.s ^^^ m
    if v.any (fun u => u.s == s) then [] else
    let r := addS ⟨s,w.b,w.a,w.c,0⟩ v
    ([false,true] : List Bool).filterMap fun keep =>
      let z1 := bif keep then z - w.c else z
      if v.length + (bif keep then 1 else 0) > e || z1 &&& g != g then none else
      some (s,z1,bif keep then r else r.filter fun u => u.s != w.s)
def nextKeys (l m g k bound z : ℕ) (v : List W) : List ProbeKey :=
  (selectedBudgets true l k v).flatMap fun y =>
    let independent := candidateChildren true l m g (k-1-y) bound z v (fun a b => a.w.r != 0 && b.w.r != 0)
    let dependent := candidateChildren true l m g (k-1-y) 0 z v (fun a b => a.w.r == 0 || b.w.r == 0)
    let unary := (candidateUnary m g (k-y) z v).flatMap fun (q,zn,r) =>
      if cov false l r != l then [] else
      (selectedBudgets false l k r).flatMap fun y' =>
        (candidateChildren false l m g (k-1-y') 0 zn r (fun a b => a.s == q || b.s == q)).map
          fun (_,u,t) => makeKey false (k-2) 0 0 u t
    (independent.map fun (s,u,r) => makeKey true (k-1) 1 s u r) ++
      (dependent.map fun (_,u,r) => makeKey false (k-1) 1 0 u r) ++ unary

def useNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)
lemma useNat_eq (n : ℕ) (f : ℕ → Bool) : useNat n f = f n := by cases n <;> rfl
def useWires : List PackedWire → (List PackedWire → Bool) → Bool
  | [], f => f []
  | (s,a,b,c,r)::v, f =>
    useNat s fun s => useNat a fun a => useNat b fun b => useNat c fun c => useNat r fun r =>
      useWires v fun t => f ((s,a,b,c,r)::t)
lemma useWires_eq (v : List PackedWire) : ∀ f, useWires v f = f v := by
  induction v with
  | nil => intro f; rfl
  | cons w v ih =>
    obtain ⟨s,a,b,c,r⟩ := w
    intro f
    simp only [useWires,useNat_eq,ih]
def useKey (q : ProbeKey) (f : ProbeKey → Bool) : Bool :=
  let (b,k,t,a,z,v) := q
  useNat k fun k => useNat t fun t => useNat a fun a => useNat z fun z =>
    useWires v fun v => f (b,k,t,a,z,v)
lemma useKey_eq (q : ProbeKey) (f : ProbeKey → Bool) : useKey q f = f q := by
  obtain ⟨b,k,t,a,z,v⟩ := q
  simp only [useKey,useNat_eq,useWires_eq]

lemma chunkJoin {α : Type} (w : ℕ) (xs : List α) (p : α → Bool) :
    ∀ n : ℕ, (xs.drop (n*w)).all p = true →
      (∀ i < n, ((xs.drop (i*w)).take w).all p = true) → xs.all p = true := by
  intro n
  induction n with
  | zero => intro left _; simpa using left
  | succ n ih =>
    intro tail parts
    apply ih _ (fun i hi => parts i (by omega))
    have rest : ((xs.drop (n*w)).drop w).all p = true := by
      simpa only [List.drop_drop,Nat.succ_mul,Nat.add_comm] using tail
    have first := parts n (Nat.lt_succ_self n)
    calc
      (xs.drop (n*w)).all p =
          (((xs.drop (n*w)).take w) ++ ((xs.drop (n*w)).drop w)).all p := by rw [List.take_append_drop]
      _ = true := by simp only [List.all_append,first,rest,Bool.and_self]

end PEqualNP.Outside.L_meta_52180.SignFront

namespace PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small
open SignFront
noncomputable def rootReply (l m g K : Nat) (q : ProbeKey) : Bool :=
  let (_,k,t,a,z,v) := q
  BinarySearch.look1 l m g K K k t a z (v.map wireBack)
noncomputable def firstProbe (l m g K H t z : Nat) (v : List W) (f : ProbeKey → Bool) :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ K) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) false true
      (nodeO (fun s z' v' => f (makeKey true (Nat.sub K 1) t s z' v')) 0 (pos t) l m g
        (Nat.sub (Nat.sub K t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def firstStart (l m g B K t p H : Nat) (v : List W) (f : ProbeKey → Bool) :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => firstProbe l m g K H t z r f) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
lemma firstProbe_eq (l m g K H t z : Nat) (v : List W) :
    firstProbe l m g K H t z v (rootReply l m g K) = BinarySearch.topC l m g K H 0 K t z v := by
  simp only [firstProbe,rootReply,makeKey,restoreWires]
  rfl
lemma firstStart_eq (l m g B K t p H : Nat) (v : List W) :
    firstStart l m g B K t p H v (rootReply l m g K) = BinarySearch.startv l m g B K t p H 0 v := by
  simp only [firstStart,firstProbe_eq,BinarySearch.startv]

def rootCandidates (l m g B K t p H : Nat) (vs : List W) : List ProbeKey :=
  vs.sublists.flatMap fun v =>
    let z := B - sumc v
    if !hasP p v || cov (pos t) l v != l || v.length > K+1-t || z &&& g != g then [] else
    (selectedBudgets (pos t) l (K+1-t) v).flatMap fun y =>
      (candidateChildren (pos t) l m g (K-t-y) 0 z v (fun a b => hb H (a.s+b.s))).map
        fun (s,u,r) => makeKey true (K-1) t s u r
noncomputable def rootProbe (l m g B K t p H : Nat) (vs : List W) (f : ProbeKey → Bool) :=
  anySub (pos t) l vs 0 (fun r => firstStart l m g B K t p H r f)
noncomputable def rootLeaf (l m g K : Nat) (q : ProbeKey) :=
  !(useKey q (rootReply l m g K))
lemma finishRoot {l m g B K t p H : Nat} {vs : List W} (keys : List ProbeKey)
    (covered : ∀ f, rootProbe l m g B K t p H vs (skipDone f keys) = false)
    (passed : keys.all (rootLeaf l m g K) = true) :
    anySub (pos t) l vs 0 (fun r => BinarySearch.startv l m g B K t p H 0 r) = false := by
  have done_ : ∀ q ∈ keys, rootReply l m g K q = false := by
    intro q hq
    simpa only [rootLeaf,useKey_eq,Bool.not_eq_true'] using List.all_eq_true.1 passed q hq
  simpa only [skipDone_eq _ _ done_,rootProbe,firstStart_eq] using covered (rootReply l m g K)

def keysRecoverAnd1R6 := rootCandidates word1 word2 word0 word53 13 1 word51 64 wiresAnd1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverRecoverAnd1R6 : ∀ f, rootProbe word1 word2 word0 word53 13 1 word51 64 wiresAnd1 (SignFront.skipDone f keysRecoverAnd1R6) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverAnd1R6K0 : ((keysRecoverAnd1R6.drop 0).take 1).all (rootLeaf word1 word2 word0 13) = true := by decide +kernel

open SignFront
noncomputable def childProbe (l m g : Nat) (q : ProbeKey) (f : ProbeKey → Bool) : Bool :=
  let (_,k,t,a,z,v) := q
  probeNext f l m g k t a z (v.map wireBack)
lemma childProbe_eq (l m g fuel : Nat) (q : ProbeKey) :
    childProbe l m g q (replyKey l m g fuel) = rootReply l m g (fuel+1) q := by
  obtain ⟨b,k,t,a,z,v⟩ := q
  exact probeNext_eq l m g fuel k t a z (v.map wireBack)
def childCandidates (l m g : Nat) (q : ProbeKey) : List ProbeKey :=
  let (_,k,t,bound,z,ws) := q
  let v := ws.map wireBack
  if t == 1 then nextKeys l m g k bound z v else
  (selectedBudgets false l (k+1) v).flatMap fun y =>
    let ind := candidateChildren false l m g (k-y) bound z v (fun a b => a.w.r != 0 && b.w.r != 0)
    let dep := candidateChildren false l m g (k-y) 0 z v (fun a b => a.w.r == 0 || b.w.r == 0)
    (ind.map fun (s,u,r) => makeKey true (k-1) 0 s u r) ++
      (dep.map fun (_,u,r) => makeKey false (k-1) 0 0 u r)
noncomputable def childLeaf (l m g fuel : Nat) (q : ProbeKey) :=
  !(useKey q (replyKey l m g fuel))
lemma finishChild {l m g fuel : Nat} (q : ProbeKey) (keys : List ProbeKey)
    (covered : ∀ f, childProbe l m g q (skipDone f keys) = false)
    (passed : keys.all (childLeaf l m g fuel) = true) :
    rootLeaf l m g (fuel+1) q = true := by
  have done_ : ∀ q ∈ keys, replyKey l m g fuel q = false := by
    intro q hq
    simpa only [childLeaf,useKey_eq,Bool.not_eq_true'] using List.all_eq_true.1 passed q hq
  have res := covered (replyKey l m g fuel)
  simpa only [rootLeaf,useKey_eq,Bool.not_eq_true',skipDone_eq _ _ done_,childProbe_eq] using res

def keyRecoverAnd1R6K1 : SignFront.ProbeKey := keysRecoverAnd1R6[1]!
def kidsRecoverAnd1R6K1 := childCandidates word1 word2 word0 keyRecoverAnd1R6K1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverRecoverAnd1R6K1 : ∀ f, childProbe word1 word2 word0 keyRecoverAnd1R6K1 (SignFront.skipDone f kidsRecoverAnd1R6K1) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverAnd1R6K1Joined : ((keysRecoverAnd1R6.drop 1).take 1).all (rootLeaf word1 word2 word0 13) = true := by
  change (rootLeaf word1 word2 word0 13 keyRecoverAnd1R6K1 && true) = true
  rw [Bool.and_true]
  apply finishChild keyRecoverAnd1R6K1 kidsRecoverAnd1R6K1 coverRecoverAnd1R6K1
  apply SignFront.chunkJoin 1 _ _ 15
  · decide +kernel
  · intro i hi
    interval_cases i <;> as_aux_lemma => decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverAnd1R6K2 : ((keysRecoverAnd1R6.drop 2).take 1).all (rootLeaf word1 word2 word0 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okFixedAnd1R6 : seedAnd1.test 64 0 = false := by
  rw [sameAnd1]
  apply finishRoot keysRecoverAnd1R6 coverRecoverAnd1R6
  apply SignFront.chunkJoin 1 _ _ 3
  · decide +kernel
  · intro j hj
    interval_cases j
    · exact passRecoverAnd1R6K0
    · exact passRecoverAnd1R6K1Joined
    · exact passRecoverAnd1R6K2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noAnd1 : ¬ Steps mask target 13 seedAnd1.nots (insert seedAnd1.smallWord base) := by
  apply checkedSeed seedAnd1 [(6291456,0),(0x801000000,0),(0xa000000000,0),(0x500000000000,0),(16,0),(word46,0),(word47,0),(word62,0),(word48,0),(word63,0),(word64,1),(64,0)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact okSeedPartAnd1R21To22
  · exact okSeedPartAnd1R24To35
  · exact okSeedPartAnd1R37To39
  · exact okSeedPartAnd1R44To46
  · exact okSeedPartAnd1R4To4
  · exact okSeedPartAnd1R59To61
  · exact okSeedPartAnd1R70To75
  · exact okSeedPartAnd1R77To79
  · exact okSeedPartAnd1R86To88
  · exact okSeedPartAnd1R92To94
  · exact okSeedPartAnd1Unary
  · exact okFixedAnd1R6

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
lemma acceptedAnd2 : Seed.test (.binary false 2 5) allBits 1 = false := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
lemma acceptedAnd3 : Seed.test (.binary false 5 6) allBits 1 = false := by decide +kernel

def seedNeg0 : Seed := .negative 0
def wiresNeg0 : List W := [⟨word49,0,word4,word4,3⟩,⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
noncomputable def testNeg0 (h ph : Nat) := anySub false word1 wiresNeg0 0 (fun r => BinarySearch.startv word1 word2 word0 word50 13 0 word49 h ph r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sameNeg0 (h ph : Nat) : seedNeg0.test h ph = testNeg0 h ph := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R12To21 : seedNeg0.test 2101248 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R22To24 : seedNeg0.test 20971520 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R37To37 : seedNeg0.test (2^37) 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R39To39 : seedNeg0.test (2^39) 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R44To44 : seedNeg0.test word13 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R4To4 : seedNeg0.test 16 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R50To50 : seedNeg0.test word31 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R59To61 : seedNeg0.test word46 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R70To75 : seedNeg0.test word47 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R77To77 : seedNeg0.test (2^77) 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R86To88 : seedNeg0.test word48 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R92To92 : seedNeg0.test (2^92) 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0R94To94 : seedNeg0.test (2^94) 0 = false := by
  rw [sameNeg0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg0Unary : seedNeg0.test word94 1 = false := by
  rw [sameNeg0]
  decide +kernel

def keysRecoverNeg0R6 := rootCandidates word1 word2 word0 word50 13 0 word49 64 wiresNeg0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverRecoverNeg0R6 : ∀ f, rootProbe word1 word2 word0 word50 13 0 word49 64 wiresNeg0 (SignFront.skipDone f keysRecoverNeg0R6) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverNeg0R6K0 : ((keysRecoverNeg0R6.drop 0).take 1).all (rootLeaf word1 word2 word0 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverNeg0R6K1 : ((keysRecoverNeg0R6.drop 1).take 1).all (rootLeaf word1 word2 word0 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverNeg0R6K2 : ((keysRecoverNeg0R6.drop 2).take 1).all (rootLeaf word1 word2 word0 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverNeg0R6K3 : ((keysRecoverNeg0R6.drop 3).take 1).all (rootLeaf word1 word2 word0 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okFixedNeg0R6 : seedNeg0.test 64 0 = false := by
  rw [sameNeg0]
  apply finishRoot keysRecoverNeg0R6 coverRecoverNeg0R6
  apply SignFront.chunkJoin 1 _ _ 4
  · decide +kernel
  · intro j hj
    interval_cases j
    · exact passRecoverNeg0R6K0
    · exact passRecoverNeg0R6K1
    · exact passRecoverNeg0R6K2
    · exact passRecoverNeg0R6K3

def keysRecoverNeg0R76 := rootCandidates word1 word2 word0 word50 13 0 word49 (2^76) wiresNeg0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverRecoverNeg0R76 : ∀ f, rootProbe word1 word2 word0 word50 13 0 word49 (2^76) wiresNeg0 (SignFront.skipDone f keysRecoverNeg0R76) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverNeg0R76K0 : ((keysRecoverNeg0R76.drop 0).take 1).all (rootLeaf word1 word2 word0 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverNeg0R76K1 : ((keysRecoverNeg0R76.drop 1).take 1).all (rootLeaf word1 word2 word0 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma passRecoverNeg0R76K2 : ((keysRecoverNeg0R76.drop 2).take 1).all (rootLeaf word1 word2 word0 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okFixedNeg0R76 : seedNeg0.test (2^76) 0 = false := by
  rw [sameNeg0]
  apply finishRoot keysRecoverNeg0R76 coverRecoverNeg0R76
  apply SignFront.chunkJoin 1 _ _ 3
  · decide +kernel
  · intro j hj
    interval_cases j
    · exact passRecoverNeg0R76K0
    · exact passRecoverNeg0R76K1
    · exact passRecoverNeg0R76K2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noNeg0 : ¬ Steps mask target 13 seedNeg0.nots (insert seedNeg0.smallWord base) := by
  apply checkedSeed seedNeg0 [(2101248,0),(20971520,0),((2^37),0),((2^39),0),(word13,0),(16,0),(word31,0),(word46,0),(word47,0),((2^77),0),(word48,0),((2^92),0),((2^94),0),(word94,1),(64,0),((2^76),0)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact okSeedPartNeg0R12To21
  · exact okSeedPartNeg0R22To24
  · exact okSeedPartNeg0R37To37
  · exact okSeedPartNeg0R39To39
  · exact okSeedPartNeg0R44To44
  · exact okSeedPartNeg0R4To4
  · exact okSeedPartNeg0R50To50
  · exact okSeedPartNeg0R59To61
  · exact okSeedPartNeg0R70To75
  · exact okSeedPartNeg0R77To77
  · exact okSeedPartNeg0R86To88
  · exact okSeedPartNeg0R92To92
  · exact okSeedPartNeg0R94To94
  · exact okSeedPartNeg0Unary
  · exact okFixedNeg0R6
  · exact okFixedNeg0R76

def seedNeg1 : Seed := .negative 5
def wiresNeg1 : List W := [⟨((projectedInput 4 6) ^^^ mz 4),0,word3,word3,3⟩,⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
noncomputable def testNeg1 (h ph : Nat) := anySub false word1 wiresNeg1 0 (fun r => BinarySearch.startv word1 word2 word0 word50 13 0 ((projectedInput 4 6) ^^^ mz 4) h ph r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sameNeg1 (h ph : Nat) : seedNeg1.test h ph = testNeg1 h ph := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1Unary : seedNeg1.test word64 1 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R4To6 : seedNeg1.test 80 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R21To22 : seedNeg1.test 6291456 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R24To35 : seedNeg1.test 0x801000000 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R37To39 : seedNeg1.test 0xa000000000 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R44To46 : seedNeg1.test 0x500000000000 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R59To61 : seedNeg1.test word46 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R70To75 : seedNeg1.test word47 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R77To79 : seedNeg1.test word62 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R86To88 : seedNeg1.test word48 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okSeedPartNeg1R92To94 : seedNeg1.test word63 0 = false := by
  rw [sameNeg1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma noNeg1 : ¬ Steps mask target 13 seedNeg1.nots (insert seedNeg1.smallWord base) := by
  apply checkedSeed seedNeg1 [(word64,1),(80,0),(6291456,0),(0x801000000,0),(0xa000000000,0),(0x500000000000,0),(word46,0),(word47,0),(word62,0),(word48,0),(word63,0)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact okSeedPartNeg1Unary
  · exact okSeedPartNeg1R4To6
  · exact okSeedPartNeg1R21To22
  · exact okSeedPartNeg1R24To35
  · exact okSeedPartNeg1R37To39
  · exact okSeedPartNeg1R44To46
  · exact okSeedPartNeg1R59To61
  · exact okSeedPartNeg1R70To75
  · exact okSeedPartNeg1R77To79
  · exact okSeedPartNeg1R86To88
  · exact okSeedPartNeg1R92To94

open BinarySearch BinarySearch.Seeded
def seedPairs (s : Seed) (cut : Nat) : List Nat :=
  allowedOrWords cut ++ s.sources.flatMap fun w =>
    [op false (s.word &&& mz 4) (w &&& mz 4), op true (s.word &&& mz 4) (w &&& mz 4)]

lemma seedPairMem (s : Seed) (cut : Nat) (d : Bool) {b : Nat} (hb : b ∈ wires s.sources 4) :
    op d (s.word &&& mz 4) b ∈ seedPairs s cut := by
  obtain ⟨w,hw,rfl⟩ := hb
  apply List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,?_⟩)
  cases d <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma seedRankSplit (s : Seed) {a : Nat} (ha : rank s.sources 4 a ≠ 0) :
    a = (s.word &&& mz 4) ∨ rank rawP 4 a ≠ 0 := by
  have h : a ∈ {x | rank s.sources 4 x ≠ 0} := ha
  rw [rank_set] at h
  obtain ⟨w,hw,rfl⟩ := h
  rcases List.mem_cons.mp hw with rfl | hraw
  · exact Or.inl rfl
  · right
    change w &&& mz 4 ∈ {x | rank rawP 4 x ≠ 0}
    rw [rank_set]
    exact ⟨w,hraw,rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma excludedAllAtSeed {cut k t : Nat} {S : Finset Nat} (f : Bool) (v w : V)
    (subset : (S : Set Nat) ⊆ wires (Seed.binary f v w).sources 4)
    (low : NoShort (mz 4) (tz 4) k t (C (mz 4) (wires (Seed.binary f v w).sources 4)))
    (earlier : EarlierBinary cut k t) :
    FrontExclusions (seedPairs (.binary f v w) cut) (rank (Seed.binary f v w).sources 4) (mz 4) (tz 4) k t S := by
  let s := Seed.binary f v w
  intro d a b ha hb bad n hn tail
  have mem {x : Nat} (h : rank s.sources 4 x ≠ 0) : x ∈ wires s.sources 4 := by
    rw [← rank_set]; exact h
  rcases seedRankSplit s ha with e | ar
  · exact bad (List.contains_iff_mem.mpr (e ▸ seedPairMem s cut d (mem hb)))
  rcases seedRankSplit s hb with e | br
  · apply bad
    rw [List.contains_iff_mem,op_comm,e]
    exact seedPairMem s cut d (mem ha)
  apply excludedAtSeed f v w subset low earlier d a b ar br _ n hn tail
  intro h
  exact bad (List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp h)))
end PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small

namespace PEqualNP.Outside.L_meta_52180.BinarySearch
def UnaryCut (ban : List Nat) (m T k t : Nat) (S : Finset Nat) : Prop :=
  t ≤ 1 ∧ ∀ a ∈ ban, ∀ n, k = n+1 → t = 1 → ¬ Steps m T n 0 (insert (a ^^^ m) (S : Set Nat))

lemma UnaryCut.zero (ban : List Nat) (m T k : Nat) (S : Finset Nat) : UnaryCut ban m T k 0 S :=
  ⟨by decide, by intro a ha n hn impossible; cases impossible⟩

lemma UnaryCut.afterBi {ban m T k t S S' R d a b} (cut : UnaryCut ban m T (k+1) t S)
    (hb : Bi R d a b S S') : UnaryCut ban m T k t S' := by
  refine ⟨cut.1,?_⟩
  rintro w hw n rfl ht tail
  apply cut.2 w hw (n+1) rfl ht
  refine Steps.bi (d := d) (a := a) (b := b) (Or.inr hb.sub.1) (Or.inr hb.sub.2.1) (tail.widen ?_)
  rintro x (hx | hx)
  · exact Or.inr (Or.inl hx)
  · rcases Finset.mem_insert.mp (hb.sub.2.2 hx) with e | h
    · exact Or.inl e
    · exact Or.inr (Or.inr h)
noncomputable def filteredMove (ban : List Nat) (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v (v.filter fun w => !ban.contains w.s))) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
noncomputable def filteredLook (ban : List Nat) (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => filteredMove ban ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
lemma filteredMoveFalse (ban : List Nat) (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : filteredMove ban F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v (v.filter fun w => !ban.contains w.s) = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v (v.filter fun w => !ban.contains w.s))) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
section
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma filteredMoveSound (ban : List Nat) (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, UnaryCut ban m T k' t S → ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : filteredMove ban F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → UnaryCut ban m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm cut hy
  obtain ⟨hA, hN⟩ := filteredMoveFalse ban F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_52180.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (cut.afterBi hb) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    obtain rfl : t0 = 0 := by have := cut.1; omega
    have admissible : wa ∈ v.filter (fun w => !ban.contains w.s) := by
      apply List.mem_filter.mpr
      refine ⟨hwa,?_⟩
      have deny : ¬ ban.contains wa.s = true := by
        intro found
        apply cut.2 wa.s (List.contains_iff_mem.mp found) (k0+1) rfl rfl
        exact hl1.steps.widen fun x hx => by simpa using hu.sub.2 hx
      rw [Bool.eq_false_iff.mpr deny]
      rfl
    have h2 := hN 0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) admissible h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (UnaryCut.zero _ _ _ _ _) (hb.min hl hm1.2)
  · have := cut.1
    omega
theorem filteredLookSound (ban : List Nat) (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), filteredLook ban l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, UnaryCut ban m T k' t S → ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [filteredLook] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk cut hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => filteredMove ban (filteredLook ban l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact filteredMoveSound X ban hR ih hs hcod hlen hy k' hk hm cut hyk
end

noncomputable def filteredOrderedLook (ban allowed : List Nat) (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih k t κ z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (filteredMove ban (filteredLook ban l m g K) l m g k t z v y) true
        (nodeO (fun s z r => allowed.contains s && ih (Nat.sub k 1) t s z r) κ (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
section
variable {R : Nat → Nat} {P : List Nat} {l m g T : Nat} (X : Ctx P l m g T)
include X
lemma filteredOneSound (ban allowed : List Nat) (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t κ z : ℕ) (v : List W) (S : Finset ℕ), f k t κ z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveG R m T κ k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → FrontExclusions allowed R m T k' t S → UnaryCut ban m T k' t S → False)
    {k t κ z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : LiveG R m T κ k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (excluded : FrontExclusions allowed R m T k' t S)
    (cut : UnaryCut ban m T k' t S)
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : filteredMove ban (filteredLook ban l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_52180.X → L_meta_52180.X → Bool) → List L_meta_52180.X → Bool,
      nodeO (fun s z r => allowed.contains s && f (k - 1) t s z r) κ (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl.live, hmW.mono (C_mono Set.subset_union_right)⟩
  have hcard := hs.rep.card
  rcases front_min hR2 hR hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hκ, hb, hl1⟩
  · exact filteredMoveSound X ban hR (filteredLookSound X ban hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ cut (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_biO X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1.live hy) hb hl1.live hκ (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 t le_rfl (by simp) (hl1.live.steps.widen fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    have permit : allowed.contains (op d wa.s wb.s) = true := by
      by_contra bad
      apply excluded d wa.s wb.s ha hb' bad k0 rfl
      exact hl1.live.steps.widen fun x hx => by simpa using hb.sub.2.2 hx
    change (allowed.contains (op d wa.s wb.s) && f _ _ _ _ _) = false at hf
    rw [permit, Bool.true_and] at hf
    refine hF _ _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_ ?_ (cut.afterBi hb)
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q u hu hq hs'
      refine hmW (q + 1) u hu (by split_ifs at hq ⊢ <;> omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
    · intro d' x y hx hy bad n hn tail
      apply excluded d' x y hx hy bad (n+1) (by omega)
      refine Steps.bi (d := d) (a := wa.s) (b := wb.s) (Or.inr hb.sub.1) (Or.inr hb.sub.2.1) (tail.widen ?_)
      rintro v (h | h)
      · exact Or.inr (Or.inl h)
      · rcases Finset.mem_insert.mp (hb.sub.2.2 h) with he | he
        · exact Or.inl he
        · exact Or.inr (Or.inr he)
theorem filteredOrderedSound (ban allowed : List Nat) (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t κ z : ℕ) (v : List W) (S : Finset ℕ),
    filteredOrderedLook ban allowed l m g K fuel k t κ z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, LiveG R m T κ k' t S → NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))) → FrontExclusions allowed R m T k' t S → UnaryCut ban m T k' t S → False := by
  intro fuel
  induction fuel with
  | zero => intro k t κ z v S h; simp [filteredOrderedLook] at h
  | succ fuel ih =>
    intro k t κ z v S h hs hcod k' hk hl hmW excluded cut
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (filteredMove ban (filteredLook ban l m g K) l m g k t z v y) true
        (nodeO (fun s z r => allowed.contains s && filteredOrderedLook ban allowed l m g K fuel (k - 1) t s z r) κ (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl.live, hmW.mono (C_mono Set.subset_union_right)⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine filteredOneSound X ban allowed hR hR2 ih hs hcod hlen hk hl hmW excluded cut hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52180.X.s e))
end

noncomputable def filteredTop (ban allowed : List Nat) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (filteredMove ban (filteredLook ban l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeO (fun s z r => allowed.contains s && filteredOrderedLook ban allowed l m g K K (Nat.sub k 1) t s z r) 0 (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
section
variable {R : Nat → Nat} {P : List Nat} {l m g T : Nat} (X : Ctx P l m g T)
include X
lemma filteredTopSound (ban allowed : List Nat) (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, filteredTop ban allowed l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NoShort m T k' t (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) (excluded : FrontExclusions allowed R m T k' t S) (cut : UnaryCut ban m T k' t S) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (filteredMove ban (filteredLook ban l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO (fun s z r => allowed.contains s && filteredOrderedLook ban allowed l m g K K (k - 1) t s z r) 0 (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (filteredMove ban (filteredLook ban l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (nodeO (fun s z r => allowed.contains s && filteredOrderedLook ban allowed l m g K K (k - 1) t s z r) 0 (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, hmW.mono (C_mono Set.subset_union_right)⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine filteredOneSound X ban allowed hR hR2 (K := K) (f := filteredOrderedLook ban allowed l m g K K) (filteredOrderedSound X ban allowed hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl.toG0 hmW excluded cut hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_52180.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_52180.X.s e)) hpb
end
end PEqualNP.Outside.L_meta_52180.BinarySearch

namespace PEqualNP.Outside.L_meta_52180.BinarySearch.Seeded
noncomputable def filteredBucket (ban allowed ys : List Nat) (must : Nat) (Q : List (Nat × Nat)) (Z K t h ph : Nat) (v : List W) :=
  let g := pL (Q.map fun _ => 16)
  let B := pL (Q.map fun e => 16+(K-t-e.2))
  hasP must v && Nat.ble v.length (K+1-t) &&
    child (fun z r => filteredTop ban allowed (lz Z) (mz Z) g K h ph K t z (r.map (mark ys (mz Z)))) g (fun f => f v) (B-sumc v)
lemma rejectFilteredBuckets (ban allowed ys : List Nat) {xs : List Nat} {must : Nat} {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (initialGood : ∀ w ∈ xs, Good (lz Z) (w &&& mz Z))
    (initialMust : must = 0 ∨ must ∈ S) (hp : pOk Z Q = true) (hL : L ≤ 16 + t) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (wires xs e.1))) (hSW : (S : Set ℕ) ⊆ wires xs Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : NoShort (mz Z) (tz Z) k t (C (mz Z) (wires xs Z)))
    (subset : wires ys Z ⊆ wires xs Z)
    (excluded : FrontExclusions allowed (rank ys Z) (mz Z) (tz Z) k t S)
    (cut : UnaryCut ban (mz Z) (tz Z) k t S)
    (M : List (Nat × Nat)) (cover : mFull M = true)
    (hchk : ∀ p ∈ M, ∀ v ∈ orderedInitials xs must Q Z (L-1) t, filteredBucket ban allowed ys must Q Z (L-1) t p.1 p.2 v = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, lower.mono (C_mono hSW)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (projectWires h3 hSW)))
  have htk := hm.size.2
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) xs
  set v := (avl (PZ Q) (mz Z) xs).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) xs) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact initialGood x hx
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP must v = true := hasP_ok (initialMust.imp id fun h => hrep.mem.1 h)
  have maskEq : (cov (pos t) (lz Z) v &&& lz Z) = lz Z := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases he : (lz Z).testBit i with
    | false => simp
    | true =>
      have hc := hcov i he
      simp at hc
      simp [hc]
  have inside : v ∈ orderedInitials xs must Q Z (L-1) t := by
    simp only [orderedInitials,List.mem_filter,List.mem_sublists,Bool.and_eq_true,beq_iff_eq]
    exact ⟨hsub,⟨hhas,hble⟩,maskEq⟩
  change Nat.ble v.length (L-1+1-t) = true at hble
  have computed : ∀ p ∈ M, filteredTop ban allowed (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L-1) p.1 p.2
      (L-1) t (pL (Q.map fun e => 16+(L-1-t-e.2))-sumc v) (v.map (mark ys (mz Z))) = false := by
    intro p hp
    have h3 := hchk p hp v inside
    simp only [filteredBucket,hhas,hble,Bool.true_and] at h3
    exact child_sound X (f := fun z r => filteredTop ban allowed (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z (r.map (mark ys (mz Z))))
      (fun h => rfl) hst hm (by omega) h3
  have mc : ∀ w ∈ v.map (mark ys (mz Z)), w.r = rank ys Z w.s := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
    exact mark_rank ys Z a
  refine filteredTopSound X ban allowed (rank_R ys Z) (rank_R2 ys Z) cover computed
    (mark_valid ys _ hst) mc (by omega) hl ?_ excluded cut
  apply lower.mono
  apply C_mono
  rw [rank_set]
  exact Set.union_subset subset hSW
lemma frozenFilteredBucket {ban allowed ys : List Nat} {must : Nat} {Q : List (Nat × Nat)}
    {Z K t l m g z H ph : Nat} {r ws : List W} {aa : List Nat}
    (qa : allowed = aa) (ql : lz Z = l) (qm : mz Z = m)
    (qg : pL (Q.map fun _ => 16) = g)
    (qz : pL (Q.map fun e => 16 + (K-t-e.2)) - sumc r = z)
    (qw : r.map (mark ys (mz Z)) = ws)
    (test : ((z &&& g) == g && filteredTop ban aa l m g K H ph K t z ws) = false) :
    filteredBucket ban allowed ys must Q Z K t H ph r = false := by
  unfold filteredBucket child
  simp only [st_eq,bR]
  rw [qz,qg,qw,ql,qm,qa]
  by_cases h : (z &&& g) == g
  · rw [h,Bool.true_and] at test
    simp [h,test]
  · have e : Nat.beq (z &&& g) g = false := by
      change ((z &&& g) == g) = false
      cases he : ((z &&& g) == g) <;> simp_all
    simp [e]
end PEqualNP.Outside.L_meta_52180.BinarySearch.Seeded

namespace PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small
open BinarySearch BinarySearch.Seeded
def originalInputs := (List.finRange 7).map inputWord

def InitialNegatives : Prop := ∀ j : Fin 2,
  ¬ Steps mask target 13 0 (insert (input (vertexRep j) ^^^ mask) base)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma unaryCutAtSeed (d : Bool) (a b : V) {S : Finset Nat}
    (subset : (S : Set Nat) ⊆ wires (Seed.binary d a b).sources 4) (negative : InitialNegatives) :
    UnaryCut originalInputs (mz 4) (tz 4) 13 1 S := by
  refine ⟨le_rfl,?_⟩
  intro w hw n hn ht tail
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  obtain rfl : n = 12 := by omega
  apply unaryRepresentatives negative v
  let s := Seed.binary d a b
  have liftS : (S : Set Nat) ⊆ insert (s.word &&& mz 4) oldBase := by
    rw [← sourcesBase]; exact fun _ h => Or.inl (subset h)
  refine Steps.bi (d := d) (a := originalWord a &&& mz 4) (b := originalWord b &&& mz 4)
    (Or.inr (rawInBase (rawIn a) 4)) (Or.inr (rawInBase (rawIn b) 4)) ?_
  rw [← maskedOp]
  have larger := tail.widen (Set.insert_subset_insert liftS (a := inputWord v ^^^ mz 4))
  rw [Set.insert_comm] at larger
  exact larger

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem signedFilteredSeed (cut : Nat) (d : Bool) (a b : V) (earlier : EarlierBinary cut 13 1)
    (negative : InitialNegatives) (Q : List (Nat × Nat)) (hq : pOk 4 Q = true)
    (floors : ∀ e ∈ Q, ∀ q u, u ≤ 1 → q < e.2+u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (wires (Seed.binary d a b).sources e.1)))
    (M : List (Nat × Nat)) (cover : mFull M = true)
    (tests : ∀ p ∈ M, ∀ v ∈ orderedInitials (Seed.binary d a b).sources ((Seed.binary d a b).word &&& mz 4) Q 4 13 1,
      filteredBucket originalInputs (seedPairs (.binary d a b) cut) (Seed.binary d a b).sources ((Seed.binary d a b).word &&& mz 4) Q 4 13 1 p.1 p.2 v = false) :
    ¬ Steps mask target 13 1 (insert (Seed.binary d a b).smallWord base) := by
  let s := Seed.binary d a b
  intro small
  have packed := toPacked (s := s) small
  rw [← sourcesBase] at packed
  obtain ⟨k,t,S,hk,ht,hcounts,hS,hl⟩ := packed.liveCount
  have low := noShortTail s
  have budget : s.nots ≤ 1 := by cases s <;> simp [Seed.nots]
  have exactK : k = 13 := by
    by_contra h
    apply low k t ht _ (hl.steps.widen hS)
    split_ifs <;> omega
  subst k
  have exactT : t = s.nots := by change t = 1; omega
  subst t
  have minS : Min Z0 (mz 4) (tz 4) 13 s.nots S :=
    ⟨hl,low.mono (by rintro x (hx | hc); exact hS hx; exact Or.inr hc)⟩
  have bits : ∀ x ∈ S, x &&& mz 4 = x := by
    intro x hx
    rcases hS hx with ⟨v,_,rfl⟩ | hz | hm
    · rw [Nat.and_assoc,Nat.and_self]
    · rw [hz]; simp
    · rw [show x = mz 4 from hm]; simp
  have nz : tz 4 ≠ 0 := by decide +kernel
  have nm : tz 4 ≠ mz 4 := by decide +kernel
  obtain ⟨noZero,noMask⟩ := minS.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) nz nm bits
  have subset : (S : Set Nat) ⊆ wires s.sources 4 := by
    intro x hx
    rcases hS hx with h | hz | hm
    · exact h
    · exact False.elim (noZero (hz ▸ hx))
    · exact False.elim (noMask ((show x = mz 4 from hm) ▸ hx))
  have used : s.word &&& mz 4 ∈ S := by
    by_contra no
    have plain : (S : Set Nat) ⊆ oldBase := by
      intro x hx
      have member := hS hx
      rw [sourcesBase] at member
      exact member.resolve_left (fun e => no (e ▸ hx))
    have candidate := hl.steps.widen plain
    exact NewZ4K13T1Bound 13 1 le_rfl (by decide) candidate
  exact rejectFilteredBuckets originalInputs (seedPairs s cut) s.sources (L := 14)
    (goodSources s) (Or.inr used) hq (by decide) (by decide) floors subset hl low (fun _ h => h)
    (excludedAllAtSeed d a b subset low earlier) (unaryCutAtSeed d a b subset negative) M cover tests

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma originalNegativesChecked : InitialNegatives := by
  intro j
  fin_cases j
  · exact noNeg0
  · exact noNeg1

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
lemma initialAndChecked : ∀ j : Fin 4, ¬ Steps mask target 13 1 (insert (op false (input (rep j).1) (input (rep j).2)) base) := by
  intro j
  fin_cases j
  · exact singleCheck (.binary false 0 1) acceptedAnd0
  · exact noAnd1
  · exact singleCheck (.binary false 2 5) acceptedAnd2
  · exact singleCheck (.binary false 5 6) acceptedAnd3

open BinarySearch BinarySearch.Seeded
def FilteredOr0Ban : List Nat := [word14,word11,word15,word18,word16,word12,word17]
def FilteredOr0Allowed : List Nat := [word32,word90,word91,word92,word93,word30,word54,word55,word56,word57,word28,word37,word38,word39,word40,word41,word42,word43,word44,word45,word26,word32,word32,word14,word32,word11,word32,0,word32,(((projectedInput 4 0) ||| (projectedInput 4 1)) &&& (projectedInput 4 3)),(((projectedInput 4 0) ||| (projectedInput 4 1)) ||| (projectedInput 4 3)),(((projectedInput 4 0) ||| (projectedInput 4 1)) &&& (projectedInput 4 4)),(((projectedInput 4 0) ||| (projectedInput 4 1)) ||| (projectedInput 4 4)),(((projectedInput 4 0) ||| (projectedInput 4 1)) &&& (projectedInput 4 5)),word95,(((projectedInput 4 0) ||| (projectedInput 4 1)) &&& (projectedInput 4 6)),(((projectedInput 4 0) ||| (projectedInput 4 1)) ||| (projectedInput 4 6)),(((projectedInput 4 0) ||| (projectedInput 4 1)) &&& (projectedInput 4 7)),(((projectedInput 4 0) ||| (projectedInput 4 1)) ||| (projectedInput 4 7))]
def FilteredOr0Wires : List W := [⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word32,word58,0,word58,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
abbrev FilteredOr0Init := avl (PZ (Seed.binary true 0 1).table) (mz 4) (Seed.binary true 0 1).sources
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FilteredOr0Only : orderedInitials (Seed.binary true 0 1).sources ((Seed.binary true 0 1).word &&& mz 4) (Seed.binary true 0 1).table 4 13 1 = [FilteredOr0Init] := rfl
def FilteredOr0Test (h ph : Nat) : Prop := ((word10 &&& word0) == word0 && filteredTop FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13 h ph 13 1 word10 FilteredOr0Wires) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FilteredOr0Bridge (h ph : Nat) (p : FilteredOr0Test h ph) : ∀ v ∈ orderedInitials (Seed.binary true 0 1).sources ((Seed.binary true 0 1).word &&& mz 4) (Seed.binary true 0 1).table 4 13 1, filteredBucket originalInputs (seedPairs (Seed.binary true 0 1) 0) (Seed.binary true 0 1).sources ((Seed.binary true 0 1).word &&& mz 4) (Seed.binary true 0 1).table 4 13 1 h ph v = false := by
  rw [FilteredOr0Only]
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  rw [show originalInputs = FilteredOr0Ban from rfl]
  exact frozenFilteredBucket (aa := FilteredOr0Allowed) (ws := FilteredOr0Wires) (l := word1) (m := word2) (g := word0) (z := word10) rfl rfl rfl rfl rfl rfl p

open SignFront BinarySearch

noncomputable def filteredReply (ban allowed : List Nat) (l m g K : Nat) (q : ProbeKey) : Bool :=
  let (_,k,t,a,z,v) := q
  allowed.contains a && filteredOrderedLook ban allowed l m g K K k t a z (v.map wireBack)

lemma filteredProbe_eq (ban allowed : List Nat) (l m g K H t z : Nat) (v : List W) :
    firstProbe l m g K H t z v (filteredReply ban allowed l m g K) = filteredTop ban allowed l m g K H 0 K t z v := by
  simp only [firstProbe,filteredReply,makeKey,restoreWires]
  rfl

def filteredCandidates (l m g K t z H : Nat) (v : List W) : List ProbeKey :=
  (selectedBudgets (pos t) l (K+1-t) v).flatMap fun y =>
    (candidateChildren (pos t) l m g (K-t-y) 0 z v (fun a b => hb H (a.s+b.s))).map
      fun (s,u,r) => makeKey true (K-1) t s u r

noncomputable def filteredLeaf (ban allowed : List Nat) (l m g K : Nat) (q : ProbeKey) : Bool :=
  !(useKey q (filteredReply ban allowed l m g K))

lemma filteredGuardFalse (guard b : Bool) (h : b = false) : (guard && b) = false := by rw [h,Bool.and_false]

lemma finishFiltered {ban allowed : List Nat} {l m g K H t z : Nat} {v : List W} (keys : List ProbeKey)
    (cover : ∀ f, firstProbe l m g K H t z v (skipDone f keys) = false)
    (pass : keys.all (filteredLeaf ban allowed l m g K) = true) :
    filteredTop ban allowed l m g K H 0 K t z v = false := by
  have done_ : ∀ q ∈ keys, filteredReply ban allowed l m g K q = false := by
    intro q hq
    simpa only [filteredLeaf,useKey_eq,Bool.not_eq_true'] using List.all_eq_true.1 pass q hq
  simpa only [skipDone_eq _ _ done_,filteredProbe_eq] using cover (filteredReply ban allowed l m g K)

def childrenFilteredOr0B2 := filteredCandidates word1 word2 word0 13 1 word10 64 FilteredOr0Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B2 : ∀ f, firstProbe word1 word2 word0 13 64 1 word10 FilteredOr0Wires (SignFront.skipDone f childrenFilteredOr0B2) = false := by intro f; rfl

open BinarySearch SignFront
noncomputable def innerFilteredReply (ban allowed : List Nat) (l m g fuel : Nat) (q : ProbeKey) : Bool :=
  let (b,k,t,a,z,v) := q
  bif b then filteredOrderedLook ban allowed l m g (fuel+1) fuel k t a z (v.map wireBack)
    else filteredLook ban l m g (fuel+1) k t z (v.map wireBack)

noncomputable def filteredChildProbe (ban allowed : List Nat) (l m g : Nat) (q : ProbeKey) (f : ProbeKey → Bool) :=
  let (_,k,t,a,z,ws) := q
  let v := ws.map wireBack
  allowed.contains a &&
    Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool)
        (filteredMove ban (fun k t z v => f (makeKey false k t 0 z v)) l m g k t z v y) true
        (nodeO (fun s z v => allowed.contains s && f (makeKey true (Nat.sub k 1) t s z v)) a (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)

lemma filteredChildProbeEq (ban allowed : List Nat) (l m g fuel : Nat) (q : ProbeKey) :
    filteredChildProbe ban allowed l m g q (innerFilteredReply ban allowed l m g fuel) =
      filteredReply ban allowed l m g (fuel+1) q := by
  obtain ⟨b,k,t,a,z,v⟩ := q
  simp only [filteredChildProbe,innerFilteredReply,makeKey,restoreWires,Bool.cond_true,Bool.cond_false,filteredReply]
  rfl
def filteredNextKeys (ban allowed : List Nat) (l m g k bound z : ℕ) (v : List W) : List ProbeKey :=
  (selectedBudgets true l k v).flatMap fun y =>
    let independent := candidateChildren true l m g (k-1-y) bound z v (fun a b => a.w.r != 0 && b.w.r != 0)
    let dependent := candidateChildren true l m g (k-1-y) 0 z v (fun a b => a.w.r == 0 || b.w.r == 0)
    let unary := (candidateUnary m g (k-y) z v).flatMap fun (q,zn,r) =>
      if ban.contains (q ^^^ m) || cov false l r != l then [] else
      (selectedBudgets false l k r).flatMap fun y' =>
        (candidateChildren false l m g (k-1-y') 0 zn r (fun a b => a.s == q || b.s == q)).map
          fun (_,u,t) => makeKey false (k-2) 0 0 u t
    ((independent.filter fun p => allowed.contains p.1).map fun (s,u,r) => makeKey true (k-1) 1 s u r) ++
      (dependent.map fun (_,u,r) => makeKey false (k-1) 1 0 u r) ++ unary

def innerFilteredKeys (ban allowed : List Nat) (l m g : Nat) (q : ProbeKey) :=
  let (_,k,_,a,z,v) := q
  filteredNextKeys ban allowed l m g k a z (v.map wireBack)

noncomputable def innerFilteredLeaf (ban allowed : List Nat) (l m g fuel : Nat) (q : ProbeKey) :=
  !(useKey q (innerFilteredReply ban allowed l m g fuel))

lemma finishFilteredChild {ban allowed : List Nat} {l m g fuel : Nat} (q : ProbeKey) (keys : List ProbeKey)
    (covered : ∀ f, filteredChildProbe ban allowed l m g q (skipDone f keys) = false)
    (pass : keys.all (innerFilteredLeaf ban allowed l m g fuel) = true) :
    filteredLeaf ban allowed l m g (fuel+1) q = true := by
  have done_ : ∀ r ∈ keys, innerFilteredReply ban allowed l m g fuel r = false := by
    intro r hr
    simpa only [innerFilteredLeaf,useKey_eq,Bool.not_eq_true'] using List.all_eq_true.1 pass r hr
  have res := covered (innerFilteredReply ban allowed l m g fuel)
  simpa only [filteredLeaf,useKey_eq,Bool.not_eq_true',skipDone_eq _ _ done_,filteredChildProbeEq] using res

lemma takeOneOfGet {α : Type} [Inhabited α] (xs : List α) (i : Nat) (p : α → Bool)
    (hi : i < xs.length) (h : p xs[i]! = true) : ((xs.drop i).take 1).all p = true := by
  rw [List.drop_eq_getElem_cons hi]
  simpa only [List.take_succ_cons,List.take_zero,List.all_cons,List.all_nil,Bool.and_true,getElem!_pos xs i hi] using h

def initialFilteredOr0B2Child0 : SignFront.ProbeKey := childrenFilteredOr0B2[0]!
def deeperFilteredOr0B2Child0 := innerFilteredKeys FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B2Child0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B2Child0 : ∀ f, filteredChildProbe FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B2Child0 (SignFront.skipDone f deeperFilteredOr0B2Child0) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B2Child0 : ((childrenFilteredOr0B2.drop 0).take 1).all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
  have joined : deeperFilteredOr0B2Child0.all (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) = true := by
    refine SignFront.chunkJoin 1 deeperFilteredOr0B2Child0 (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) 92 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i <;> as_aux_lemma => decide +kernel
  have h := finishFilteredChild (fuel := 12) initialFilteredOr0B2Child0 deeperFilteredOr0B2Child0 coverFilteredOr0B2Child0 joined
  exact takeOneOfGet childrenFilteredOr0B2 0 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) (by decide +kernel) h

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B2 : FilteredOr0Test 64 0 := by
  have joined : childrenFilteredOr0B2.all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr0B2 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) 6 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · exact fixedFilteredOr0B2Child0
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr0Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := 64) (t := 1) (z := word10) (v := FilteredOr0Wires) childrenFilteredOr0B2 coverFilteredOr0B2 joined)

def childrenFilteredOr0B3 := filteredCandidates word1 word2 word0 13 1 word10 131072 FilteredOr0Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B3 : ∀ f, firstProbe word1 word2 word0 13 131072 1 word10 FilteredOr0Wires (SignFront.skipDone f childrenFilteredOr0B3) = false := by intro f; rfl

def initialFilteredOr0B3Child1 : SignFront.ProbeKey := childrenFilteredOr0B3[1]!
def deeperFilteredOr0B3Child1 := innerFilteredKeys FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B3Child1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B3Child1 : ∀ f, filteredChildProbe FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B3Child1 (SignFront.skipDone f deeperFilteredOr0B3Child1) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B3Child1 : ((childrenFilteredOr0B3.drop 1).take 1).all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
  have joined : deeperFilteredOr0B3Child1.all (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) = true := by
    refine SignFront.chunkJoin 1 deeperFilteredOr0B3Child1 (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) 55 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i <;> as_aux_lemma => decide +kernel
  have h := finishFilteredChild (fuel := 12) initialFilteredOr0B3Child1 deeperFilteredOr0B3Child1 coverFilteredOr0B3Child1 joined
  exact takeOneOfGet childrenFilteredOr0B3 1 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) (by decide +kernel) h

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B3 : FilteredOr0Test 131072 0 := by
  have joined : childrenFilteredOr0B3.all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr0B3 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) 3 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · exact fixedFilteredOr0B3Child1
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr0Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := 131072) (t := 1) (z := word10) (v := FilteredOr0Wires) childrenFilteredOr0B3 coverFilteredOr0B3 joined)

def childrenFilteredOr0B4 := filteredCandidates word1 word2 word0 13 1 word10 (2^21) FilteredOr0Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B4 : ∀ f, firstProbe word1 word2 word0 13 (2^21) 1 word10 FilteredOr0Wires (SignFront.skipDone f childrenFilteredOr0B4) = false := by intro f; rfl

def initialFilteredOr0B4Child0 : SignFront.ProbeKey := childrenFilteredOr0B4[0]!
def deeperFilteredOr0B4Child0 := innerFilteredKeys FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B4Child0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B4Child0 : ∀ f, filteredChildProbe FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B4Child0 (SignFront.skipDone f deeperFilteredOr0B4Child0) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B4Child0 : ((childrenFilteredOr0B4.drop 0).take 1).all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
  have joined : deeperFilteredOr0B4Child0.all (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) = true := by
    refine SignFront.chunkJoin 1 deeperFilteredOr0B4Child0 (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) 44 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i <;> as_aux_lemma => decide +kernel
  have h := finishFilteredChild (fuel := 12) initialFilteredOr0B4Child0 deeperFilteredOr0B4Child0 coverFilteredOr0B4Child0 joined
  exact takeOneOfGet childrenFilteredOr0B4 0 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) (by decide +kernel) h

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B4 : FilteredOr0Test (2^21) 0 := by
  have joined : childrenFilteredOr0B4.all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr0B4 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) 2 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · exact fixedFilteredOr0B4Child0
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr0Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := (2^21)) (t := 1) (z := word10) (v := FilteredOr0Wires) childrenFilteredOr0B4 coverFilteredOr0B4 joined)

def childrenFilteredOr0B6 := filteredCandidates word1 word2 word0 13 1 word10 (2^24) FilteredOr0Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B6 : ∀ f, firstProbe word1 word2 word0 13 (2^24) 1 word10 FilteredOr0Wires (SignFront.skipDone f childrenFilteredOr0B6) = false := by intro f; rfl

def initialFilteredOr0B6Child0 : SignFront.ProbeKey := childrenFilteredOr0B6[0]!
def deeperFilteredOr0B6Child0 := innerFilteredKeys FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B6Child0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B6Child0 : ∀ f, filteredChildProbe FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B6Child0 (SignFront.skipDone f deeperFilteredOr0B6Child0) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B6Child0 : ((childrenFilteredOr0B6.drop 0).take 1).all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
  have joined : deeperFilteredOr0B6Child0.all (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) = true := by
    refine SignFront.chunkJoin 1 deeperFilteredOr0B6Child0 (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) 32 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i <;> as_aux_lemma => decide +kernel
  have h := finishFilteredChild (fuel := 12) initialFilteredOr0B6Child0 deeperFilteredOr0B6Child0 coverFilteredOr0B6Child0 joined
  exact takeOneOfGet childrenFilteredOr0B6 0 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) (by decide +kernel) h

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B6 : FilteredOr0Test (2^24) 0 := by
  have joined : childrenFilteredOr0B6.all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr0B6 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) 2 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · exact fixedFilteredOr0B6Child0
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr0Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := (2^24)) (t := 1) (z := word10) (v := FilteredOr0Wires) childrenFilteredOr0B6 coverFilteredOr0B6 joined)

def childrenFilteredOr0B9 := filteredCandidates word1 word2 word0 13 1 word10 (2^39) FilteredOr0Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B9 : ∀ f, firstProbe word1 word2 word0 13 (2^39) 1 word10 FilteredOr0Wires (SignFront.skipDone f childrenFilteredOr0B9) = false := by intro f; rfl

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B9 : FilteredOr0Test (2^39) 0 := by
  have joined : childrenFilteredOr0B9.all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr0B9 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) 3 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr0Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := (2^39)) (t := 1) (z := word10) (v := FilteredOr0Wires) childrenFilteredOr0B9 coverFilteredOr0B9 joined)

def childrenFilteredOr0B12 := filteredCandidates word1 word2 word0 13 1 word10 word31 FilteredOr0Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B12 : ∀ f, firstProbe word1 word2 word0 13 word31 1 word10 FilteredOr0Wires (SignFront.skipDone f childrenFilteredOr0B12) = false := by intro f; rfl

def initialFilteredOr0B12Child1 : SignFront.ProbeKey := childrenFilteredOr0B12[1]!
def deeperFilteredOr0B12Child1 := innerFilteredKeys FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B12Child1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B12Child1 : ∀ f, filteredChildProbe FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B12Child1 (SignFront.skipDone f deeperFilteredOr0B12Child1) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B12Child1 : ((childrenFilteredOr0B12.drop 1).take 1).all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
  have joined : deeperFilteredOr0B12Child1.all (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) = true := by
    refine SignFront.chunkJoin 1 deeperFilteredOr0B12Child1 (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) 53 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i <;> as_aux_lemma => decide +kernel
  have h := finishFilteredChild (fuel := 12) initialFilteredOr0B12Child1 deeperFilteredOr0B12Child1 coverFilteredOr0B12Child1 joined
  exact takeOneOfGet childrenFilteredOr0B12 1 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) (by decide +kernel) h

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B12 : FilteredOr0Test word31 0 := by
  have joined : childrenFilteredOr0B12.all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr0B12 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) 3 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · exact fixedFilteredOr0B12Child1
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr0Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := word31) (t := 1) (z := word10) (v := FilteredOr0Wires) childrenFilteredOr0B12 coverFilteredOr0B12 joined)

def childrenFilteredOr0B15 := filteredCandidates word1 word2 word0 13 1 word10 0x400000000000000000 FilteredOr0Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B15 : ∀ f, firstProbe word1 word2 word0 13 0x400000000000000000 1 word10 FilteredOr0Wires (SignFront.skipDone f childrenFilteredOr0B15) = false := by intro f; rfl

def initialFilteredOr0B15Child0 : SignFront.ProbeKey := childrenFilteredOr0B15[0]!
def deeperFilteredOr0B15Child0 := innerFilteredKeys FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B15Child0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr0B15Child0 : ∀ f, filteredChildProbe FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 initialFilteredOr0B15Child0 (SignFront.skipDone f deeperFilteredOr0B15Child0) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B15Child0 : ((childrenFilteredOr0B15.drop 0).take 1).all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
  have joined : deeperFilteredOr0B15Child0.all (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) = true := by
    refine SignFront.chunkJoin 1 deeperFilteredOr0B15Child0 (innerFilteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 12) 37 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i <;> as_aux_lemma => decide +kernel
  have h := finishFilteredChild (fuel := 12) initialFilteredOr0B15Child0 deeperFilteredOr0B15Child0 coverFilteredOr0B15Child0 joined
  exact takeOneOfGet childrenFilteredOr0B15 0 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) (by decide +kernel) h

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr0B15 : FilteredOr0Test 0x400000000000000000 0 := by
  have joined : childrenFilteredOr0B15.all (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr0B15 (filteredLeaf FilteredOr0Ban FilteredOr0Allowed word1 word2 word0 13) 2 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · exact fixedFilteredOr0B15Child0
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr0Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := 0x400000000000000000) (t := 1) (z := word10) (v := FilteredOr0Wires) childrenFilteredOr0B15 coverFilteredOr0B15 joined)

def FilteredOr0Bands : List (Nat × Nat) := [(word96,1),(16,0),(64,0),(131072,0),((2^21),0),((2^22),0),((2^24),0),((2^32),0),((2^37),0),((2^39),0),(word13,0),(word36,0),(word31,0),(word19,0),((2^65),0),(0x400000000000000000,0),((2^75),0),((2^77),0),((2^86),0),((2^88),0),((2^92),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allFilteredOr0 : ∀ p ∈ FilteredOr0Bands, FilteredOr0Test p.1 p.2 := by
  intro p hp
  simp only [FilteredOr0Bands,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · exact fixedFilteredOr0B2
  · exact fixedFilteredOr0B3
  · exact fixedFilteredOr0B4
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · exact fixedFilteredOr0B6
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · exact fixedFilteredOr0B9
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · exact fixedFilteredOr0B12
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · exact fixedFilteredOr0B15
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr0Test; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma certFilteredOr0 : ¬ Steps mask target 13 1 (insert (op true (input 0) (input 1)) base) := by
  refine signedFilteredSeed 0 true 0 1 ?_ originalNegativesChecked (Seed.binary true 0 1).table (by decide +kernel) ?_ FilteredOr0Bands (by decide +kernel) ?_
  · intro d i prior
    cases d with
    | false => exact initialAndChecked i
    | true =>
      have bound : i.val < 0 := prior.resolve_left (by decide)
      omega
  · exact tableSound (Seed.binary true 0 1)
  · intro p hp
    exact FilteredOr0Bridge p.1 p.2 (allFilteredOr0 p hp)

open BinarySearch BinarySearch.Seeded
def FilteredOr1Allowed : List Nat := [word30,word54,word55,word56,word57,word28,word37,word38,word39,word40,word41,word42,word43,word44,word45,word26,word30,word30,(((projectedInput 4 1) ||| (projectedInput 4 5)) &&& (projectedInput 4 0)),word95,word11,word30,0,word30,(((projectedInput 4 1) ||| (projectedInput 4 5)) &&& (projectedInput 4 3)),(((projectedInput 4 1) ||| (projectedInput 4 3)) ||| (projectedInput 4 5)),(((projectedInput 4 1) ||| (projectedInput 4 5)) &&& (projectedInput 4 4)),(((projectedInput 4 1) ||| (projectedInput 4 4)) ||| (projectedInput 4 5)),word16,word30,(((projectedInput 4 1) ||| (projectedInput 4 5)) &&& (projectedInput 4 6)),(((projectedInput 4 1) ||| (projectedInput 4 5)) ||| (projectedInput 4 6)),(((projectedInput 4 1) ||| (projectedInput 4 5)) &&& (projectedInput 4 7)),(((projectedInput 4 1) ||| (projectedInput 4 5)) ||| (projectedInput 4 7))]
def FilteredOr1Wires : List W := [⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word30,word59,0,word59,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
abbrev FilteredOr1Init := avl (PZ (Seed.binary true 1 4).table) (mz 4) (Seed.binary true 1 4).sources
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FilteredOr1Only : orderedInitials (Seed.binary true 1 4).sources ((Seed.binary true 1 4).word &&& mz 4) (Seed.binary true 1 4).table 4 13 1 = [FilteredOr1Init] := rfl
def FilteredOr1Test (h ph : Nat) : Prop := ((word27 &&& word0) == word0 && filteredTop FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 13 h ph 13 1 word27 FilteredOr1Wires) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FilteredOr1Bridge (h ph : Nat) (p : FilteredOr1Test h ph) : ∀ v ∈ orderedInitials (Seed.binary true 1 4).sources ((Seed.binary true 1 4).word &&& mz 4) (Seed.binary true 1 4).table 4 13 1, filteredBucket originalInputs (seedPairs (Seed.binary true 1 4) 1) (Seed.binary true 1 4).sources ((Seed.binary true 1 4).word &&& mz 4) (Seed.binary true 1 4).table 4 13 1 h ph v = false := by
  rw [FilteredOr1Only]
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  rw [show originalInputs = FilteredOr0Ban from rfl]
  exact frozenFilteredBucket (aa := FilteredOr1Allowed) (ws := FilteredOr1Wires) (l := word1) (m := word2) (g := word0) (z := word27) rfl rfl rfl rfl rfl rfl p

def childrenFilteredOr1B4 := filteredCandidates word1 word2 word0 13 1 word27 (2^21) FilteredOr1Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr1B4 : ∀ f, firstProbe word1 word2 word0 13 (2^21) 1 word27 FilteredOr1Wires (SignFront.skipDone f childrenFilteredOr1B4) = false := by intro f; rfl

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr1B4 : FilteredOr1Test (2^21) 0 := by
  have joined : childrenFilteredOr1B4.all (filteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr1B4 (filteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 13) 2 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr1Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := (2^21)) (t := 1) (z := word27) (v := FilteredOr1Wires) childrenFilteredOr1B4 coverFilteredOr1B4 joined)

def childrenFilteredOr1B9 := filteredCandidates word1 word2 word0 13 1 word27 (2^39) FilteredOr1Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr1B9 : ∀ f, firstProbe word1 word2 word0 13 (2^39) 1 word27 FilteredOr1Wires (SignFront.skipDone f childrenFilteredOr1B9) = false := by intro f; rfl

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr1B9 : FilteredOr1Test (2^39) 0 := by
  have joined : childrenFilteredOr1B9.all (filteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr1B9 (filteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 13) 3 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr1Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := (2^39)) (t := 1) (z := word27) (v := FilteredOr1Wires) childrenFilteredOr1B9 coverFilteredOr1B9 joined)

def childrenFilteredOr1B12 := filteredCandidates word1 word2 word0 13 1 word27 word36 FilteredOr1Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr1B12 : ∀ f, firstProbe word1 word2 word0 13 word36 1 word27 FilteredOr1Wires (SignFront.skipDone f childrenFilteredOr1B12) = false := by intro f; rfl

def initialFilteredOr1B12Child1 : SignFront.ProbeKey := childrenFilteredOr1B12[1]!
def deeperFilteredOr1B12Child1 := innerFilteredKeys FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 initialFilteredOr1B12Child1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr1B12Child1 : ∀ f, filteredChildProbe FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 initialFilteredOr1B12Child1 (SignFront.skipDone f deeperFilteredOr1B12Child1) = false := by intro f; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr1B12Child1 : ((childrenFilteredOr1B12.drop 1).take 1).all (filteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 13) = true := by
  have joined : deeperFilteredOr1B12Child1.all (innerFilteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 12) = true := by
    refine SignFront.chunkJoin 1 deeperFilteredOr1B12Child1 (innerFilteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 12) 52 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i <;> as_aux_lemma => decide +kernel
  have h := finishFilteredChild (fuel := 12) initialFilteredOr1B12Child1 deeperFilteredOr1B12Child1 coverFilteredOr1B12Child1 joined
  exact takeOneOfGet childrenFilteredOr1B12 1 (filteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 13) (by decide +kernel) h

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr1B12 : FilteredOr1Test word36 0 := by
  have joined : childrenFilteredOr1B12.all (filteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr1B12 (filteredLeaf FilteredOr0Ban FilteredOr1Allowed word1 word2 word0 13) 3 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · exact fixedFilteredOr1B12Child1
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr1Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := word36) (t := 1) (z := word27) (v := FilteredOr1Wires) childrenFilteredOr1B12 coverFilteredOr1B12 joined)

def FilteredOr1Bands : List (Nat × Nat) := [(word97,1),(16,0),(64,0),(32768,0),((2^21),0),((2^22),0),((2^24),0),((2^30),0),((2^37),0),((2^39),0),(word13,0),((2^46),0),(word36,0),(word19,0),(word52,0),(0x400000000000000000,0),((2^75),0),((2^77),0),((2^86),0),((2^88),0),((2^92),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allFilteredOr1 : ∀ p ∈ FilteredOr1Bands, FilteredOr1Test p.1 p.2 := by
  intro p hp
  simp only [FilteredOr1Bands,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · exact fixedFilteredOr1B4
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · exact fixedFilteredOr1B9
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · exact fixedFilteredOr1B12
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr1Test; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma certFilteredOr1 : ¬ Steps mask target 13 1 (insert (op true (input 1) (input 4)) base) := by
  refine signedFilteredSeed 1 true 1 4 ?_ originalNegativesChecked (Seed.binary true 1 4).table (by decide +kernel) ?_ FilteredOr1Bands (by decide +kernel) ?_
  · intro d i prior
    cases d with
    | false => exact initialAndChecked i
    | true =>
      have bound : i.val < 1 := prior.resolve_left (by decide)
      fin_cases i
      · exact certFilteredOr0
      · norm_num at bound
      · norm_num at bound
      · norm_num at bound
  · exact tableSound (Seed.binary true 1 4)
  · intro p hp
    exact FilteredOr1Bridge p.1 p.2 (allFilteredOr1 p hp)

open BinarySearch.Seeded
abbrev starts (s : Seed) (z : Nat) := C (mz z) (wires s.sources z)
abbrev Floor (s : Seed) (z h t : Nat) :=
  ∀ q u, u ≤ t → q < h + u → ¬ Steps (mz z) (tz z) q u (starts s z)

lemma binaryGoodAt {d : Bool} {a b : V} (z : Nat) :
    ∀ w ∈ (Seed.binary d a b).sources, Good (lz z) (w &&& mz z) := by
  have raw : ∀ w ∈ rawP, Good (lz z) (w &&& mz z) := by
    intro w hw
    exact wire_good (by simpa only [rawG,rawL,six,List.map_nil,List.append_nil] using hw) z
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hr
  · rw [Seed.word,maskedOp]; exact op_good d (raw _ (rawIn a)) (raw _ (rawIn b))
  · exact raw _ hr

theorem rejectAt (s : Seed) (z k t : Nat) (Q M : List (Nat × Nat))
    (good : ∀ w ∈ s.sources, Good (lz z) (w &&& mz z))
    (hp : pOk z Q = true) (size : k+1 ≤ 16+t)
    (cuts : ∀ e ∈ Q, Floor s e.1 e.2 t)
    (low : NoShort (mz z) (tz z) k t (starts s z))
    (plain : ¬ Steps (mz z) (tz z) k t (oldAt z))
    (cover : mFull M = true)
    (tests : ∀ p ∈ M, check s.sources (s.word &&& mz z) Q z k t p.1 p.2 = false) :
    ¬ Steps (mz z) (tz z) k t (starts s z) := by
  intro candidate
  obtain ⟨k',t',S,hk,ht,hc,hS,hl⟩ := candidate.liveCount
  have kk : k' = k := by
    by_contra h
    apply low k' t' ht _ (hl.steps.widen hS)
    split_ifs <;> omega
  subst k'
  have tt : t' = t := by omega
  subst t'
  have minS : Min Z0 (mz z) (tz z) k t S :=
    ⟨hl,low.mono (by rintro x (hx | hc); exact hS hx; exact Or.inr hc)⟩
  have bits : ∀ x ∈ S, x &&& mz z = x := by
    intro x hx
    rcases hS hx with ⟨v,_,rfl⟩ | hz | hm
    · rw [Nat.and_assoc,Nat.and_self]
    · rw [hz]; simp
    · rw [show x = mz z from hm]; simp
  have conditions := hp
  simp only [pOk,Bool.and_eq_true,Bool.not_eq_true'] at conditions
  have ne {x y : Nat} (h : Nat.beq x y = false) : x ≠ y := by
    intro e; rw [e,Nat.beq_refl] at h; contradiction
  obtain ⟨noZero,noMask⟩ := minS.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self])
    (ne conditions.1.1) (ne conditions.1.2) bits
  have subset : (S : Set Nat) ⊆ wires s.sources z := by
    intro x hx
    rcases hS hx with h | hz | hm
    · exact h
    · exact False.elim (noZero (hz ▸ hx))
    · exact False.elim (noMask ((show x = mz z from hm) ▸ hx))
  have used : s.word &&& mz z ∈ S := by
    by_contra no
    apply plain (hl.steps.widen ?_)
    intro x hx
    have member := hS hx
    change x ∈ C (mz z) (wires s.sources z) at member
    rw [sourcesBase] at member
    exact member.resolve_left (fun e => no (e ▸ hx))
  exact reject (L := k+1) good (Or.inr used) hp size (by omega) cuts subset hl low M cover
    (by simpa only [Nat.add_sub_cancel] using tests)

noncomputable def projectedTest (s : Seed) (z h t : Nat) :=
  check s.sources (s.word &&& mz z) (pr s.table z) z (h+t) t allBits 1

lemma checkFrozenProjection (s : Seed) (z h t : Nat) (ws : List W) (g b p : Nat)
    (hw : avl (PZ (pr s.table z)) (mz z) s.sources = ws)
    (hg : pL ((pr s.table z).map fun _ => 16) = g)
    (hb : pL ((pr s.table z).map fun e => 16 + (h - e.2)) = b)
    (hp : s.word &&& mz z = p)
    (test : anySub (pos t) (lz z) ws 0 (fun r => BinarySearch.startv (lz z) (mz z) g b (h+t) t p allBits 1 r) = false) :
    projectedTest s z h t = false := by
  unfold projectedTest BinarySearch.Seeded.check
  simp only [frc_eq,st_eq,Nat.add_sub_cancel]
  rwa [hw,hg,hb,hp]

lemma recoverFloor {d : Bool} {a b : V} (z h : Nat)
    (root : (z,h) ∈ (Seed.binary d a b).table)
    (old : HasGrade 1 (z,h+1)) (cap : h+1 ≤ 16)
    (ok : pOk z (pr (Seed.binary d a b).table z) = true)
    (zero : projectedTest (.binary d a b) z h 0 = false)
    (one : projectedTest (.binary d a b) z h 1 = false) :
    Floor (.binary d a b) z (h+1) 1 := by
  let s := Seed.binary d a b
  have known : Floor s z h 1 := tableSound s (z,h) root
  have cuts (t : Nat) (ht : t ≤ 1) : ∀ e ∈ pr s.table z, Floor s e.1 e.2 t := by
    intro e he q u hu hq
    exact tableSound s e (List.mem_of_mem_filter he) q u (by change u ≤ 1; omega) hq
  have test (t : Nat) (ht : t ≤ 1) (chk : projectedTest s z h t = false)
      (low : NoShort (mz z) (tz z) (h+t) t (starts s z)) :
      ¬ Steps (mz z) (tz z) (h+t) t (starts s z) := by
    apply rejectAt s z (h+t) t (pr s.table z) [(allBits,1)] (binaryGoodAt z) ok
      (by omega) (cuts t ht) low (old (h+t) t ht (by change h+t < h+1+t; omega)) allCovered
    simpa [projectedTest] using chk
  have mono : ¬ Steps (mz z) (tz z) h 0 (starts s z) := by
    apply test 0 (by decide) zero
    intro q u hu hq
    exact known q u (by omega) (by split_ifs at hq <;> omega)
  have sign : ¬ Steps (mz z) (tz z) (h+1) 1 (starts s z) := by
    apply test 1 (by decide) one
    intro q u hu hq st
    by_cases eq : u = 0
    · subst u
      by_cases k : q = h
      · exact mono (k ▸ st)
      · exact known q 0 (by decide) (by simp at hq; omega) st
    · exact known q u hu (by split_ifs at hq <;> omega) st
  intro q u hu hq st
  by_cases short : q < h+u
  · exact known q u hu short st
  have eq : q = h+u := by omega
  subst q
  obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
  · exact mono st
  · exact sign st

open BinarySearch.Seeded
def boosted (s : Seed) (zs : List Nat) :=
  s.table.map fun e => (e.1, if e.1 ∈ zs then e.2+1 else e.2)

private def wsProjectionOr2Z5T0 : List W := [⟨(projectedInput 5 7),word20,0,word20,3⟩,⟨word65,(2^65),0,(2^65),3⟩,⟨(projectedInput 5 6),word21,0,word21,3⟩,⟨(projectedInput 5 5),word22,0,word22,3⟩,⟨(projectedInput 5 4),word23,0,word23,3⟩,⟨(projectedInput 5 3),word24,0,word24,3⟩,⟨(projectedInput 5 1),word25,0,word25,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z5T0 : projectedTest projectionSeed 5 9 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z5T0 word35 word98 word65 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z5T1 : projectedTest projectionSeed 5 9 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z5T0 word35 word98 word65 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z5 : Floor projectionSeed 5 10 1 :=
  recoverFloor 5 9 (by decide +kernel) (wheelBounds_ok (5,10) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z5T0 calcProjectionOr2Z5T1

private def wsProjectionOr2Z6T0 : List W := [⟨(projectedInput 6 7),word20,0,word20,3⟩,⟨word66,(2^65),0,(2^65),3⟩,⟨(projectedInput 6 6),word21,0,word21,3⟩,⟨(projectedInput 6 5),word22,0,word22,3⟩,⟨(projectedInput 6 4),word23,0,word23,3⟩,⟨(projectedInput 6 0),word25,0,word25,3⟩,⟨(projectedInput 6 3),word24,0,word24,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z6T0 : projectedTest projectionSeed 6 9 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z6T0 word35 word99 word66 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z6T1 : projectedTest projectionSeed 6 9 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z6T0 word35 word99 word66 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z6 : Floor projectionSeed 6 10 1 :=
  recoverFloor 6 9 (by decide +kernel) (wheelBounds_ok (6,10) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z6T0 calcProjectionOr2Z6T1

private def wsProjectionOr2Z20T0 : List W := [⟨(projectedInput 20 7),word20,0,word20,3⟩,⟨word67,0x400000000000000000,0,0x400000000000000000,3⟩,⟨(projectedInput 20 6),word21,0,word21,3⟩,⟨(projectedInput 20 5),word22,0,word22,3⟩,⟨(projectedInput 20 0),word25,0,word25,3⟩,⟨(projectedInput 20 3),word23,0,word23,3⟩,⟨(projectedInput 20 1),word24,0,word24,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z20T0 : projectedTest projectionSeed 20 9 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z20T0 word35 word100 word67 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z20T1 : projectedTest projectionSeed 20 9 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z20T0 word35 word100 word67 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z20 : Floor projectionSeed 20 10 1 :=
  recoverFloor 20 9 (by decide +kernel) (wheelBounds_ok (20,10) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z20T0 calcProjectionOr2Z20T1

private def wsProjectionOr2Z36T0 : List W := [⟨(projectedInput 36 7),word20,0,word20,3⟩,⟨word68,0x400000000000000000,0,0x400000000000000000,3⟩,⟨(projectedInput 36 6),word21,0,word21,3⟩,⟨(projectedInput 36 4),word22,0,word22,3⟩,⟨(projectedInput 36 3),word23,0,word23,3⟩,⟨(projectedInput 36 1),word24,0,word24,3⟩,⟨(projectedInput 36 0),word25,0,word25,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z36T0 : projectedTest projectionSeed 36 9 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z36T0 word35 word101 word68 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z36T1 : projectedTest projectionSeed 36 9 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z36T0 word35 word101 word68 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z36 : Floor projectionSeed 36 10 1 :=
  recoverFloor 36 9 (by decide +kernel) (wheelBounds_ok (36,10) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z36T0 calcProjectionOr2Z36T1

private def wsProjectionOr2Z21T0 : List W := [⟨(projectedInput 21 7),(2^20),0,(2^20),3⟩,⟨word69,0,0,0,3⟩,⟨(projectedInput 21 6),32768,0,32768,3⟩,⟨(projectedInput 21 5),1024,0,1024,3⟩,⟨(projectedInput 21 3),32,0,32,3⟩,⟨(projectedInput 21 1),1,0,1,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z21T0 : projectedTest projectionSeed 21 7 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z21T0 17318416 20532753 word69 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z21T1 : projectedTest projectionSeed 21 7 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z21T0 17318416 20532753 word69 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z21 : Floor projectionSeed 21 8 1 :=
  recoverFloor 21 7 (by decide +kernel) (wheelBounds_ok (21,8) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z21T0 calcProjectionOr2Z21T1

private def wsProjectionOr2Z37T0 : List W := [⟨(projectedInput 37 7),(2^20),0,(2^20),3⟩,⟨word70,0,0,0,3⟩,⟨(projectedInput 37 6),32768,0,32768,3⟩,⟨(projectedInput 37 4),1024,0,1024,3⟩,⟨(projectedInput 37 3),32,0,32,3⟩,⟨(projectedInput 37 1),1,0,1,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z37T0 : projectedTest projectionSeed 37 7 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z37T0 17318416 20532755 word70 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z37T1 : projectedTest projectionSeed 37 7 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z37T0 17318416 20532755 word70 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z37 : Floor projectionSeed 37 8 1 :=
  recoverFloor 37 7 (by decide +kernel) (wheelBounds_ok (37,8) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z37T0 calcProjectionOr2Z37T1

private def wsProjectionOr2Z38T0 : List W := [⟨(projectedInput 38 7),(2^20),0,(2^20),3⟩,⟨word71,0,0,0,3⟩,⟨(projectedInput 38 6),32768,0,32768,3⟩,⟨(projectedInput 38 4),1024,0,1024,3⟩,⟨(projectedInput 38 3),32,0,32,3⟩,⟨(projectedInput 38 0),1,0,1,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z38T0 : projectedTest projectionSeed 38 7 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z38T0 17318416 20530707 word71 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z38T1 : projectedTest projectionSeed 38 7 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z38T0 17318416 20530707 word71 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z38 : Floor projectionSeed 38 8 1 :=
  recoverFloor 38 7 (by decide +kernel) (wheelBounds_ok (38,8) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z38T0 calcProjectionOr2Z38T1

private def wsProjectionOr2Z133T0 : List W := [⟨word72,0,0,0,3⟩,⟨(projectedInput 133 6),(2^20),0,(2^20),3⟩,⟨(projectedInput 133 5),32768,0,32768,3⟩,⟨(projectedInput 133 4),1024,0,1024,3⟩,⟨(projectedInput 133 3),32,0,32,3⟩,⟨(projectedInput 133 1),1,0,1,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z133T0 : projectedTest projectionSeed 133 6 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z133T0 17318416 19483186 word72 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z133T1 : projectedTest projectionSeed 133 6 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z133T0 17318416 19483186 word72 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z133 : Floor projectionSeed 133 7 1 :=
  recoverFloor 133 6 (by decide +kernel) (wheelBounds_ok (133,7) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z133T0 calcProjectionOr2Z133T1

private def wsProjectionOr2Z164T0 : List W := [⟨word73,0,0,0,3⟩,⟨(projectedInput 164 6),(2^20),0,(2^20),3⟩,⟨(projectedInput 164 4),32768,0,32768,3⟩,⟨(projectedInput 164 3),1024,0,1024,3⟩,⟨(projectedInput 164 1),32,0,32,3⟩,⟨(projectedInput 164 0),1,0,1,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z164T0 : projectedTest projectionSeed 164 6 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z164T0 17318416 19482194 word73 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z164T1 : projectedTest projectionSeed 164 6 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z164T0 17318416 19482194 word73 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z164 : Floor projectionSeed 164 7 1 :=
  recoverFloor 164 6 (by decide +kernel) (wheelBounds_ok (164,7) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z164T0 calcProjectionOr2Z164T1

private def wsProjectionOr2Z39T0 : List W := [⟨(projectedInput 39 7),0,0,0,3⟩,⟨word74,0,0,0,3⟩,⟨(projectedInput 39 6),0,0,0,3⟩,⟨(projectedInput 39 4),0,0,0,3⟩,⟨(projectedInput 39 3),0,0,0,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z39T0 : projectedTest projectionSeed 39 4 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z39T0 0 0 word74 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z39T1 : projectedTest projectionSeed 39 4 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z39T0 0 0 word74 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z39 : Floor projectionSeed 39 5 1 :=
  recoverFloor 39 4 (by decide +kernel) (wheelBounds_ok (39,5) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z39T0 calcProjectionOr2Z39T1

private def wsProjectionOr2Z53T0 : List W := [⟨(projectedInput 53 7),0,0,0,3⟩,⟨word75,0,0,0,3⟩,⟨(projectedInput 53 6),0,0,0,3⟩,⟨(projectedInput 53 3),0,0,0,3⟩,⟨(projectedInput 53 1),0,0,0,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z53T0 : projectedTest projectionSeed 53 4 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z53T0 0 0 word75 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z53T1 : projectedTest projectionSeed 53 4 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z53T0 0 0 word75 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z53 : Floor projectionSeed 53 5 1 :=
  recoverFloor 53 4 (by decide +kernel) (wheelBounds_ok (53,5) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z53T0 calcProjectionOr2Z53T1

private def wsProjectionOr2Z149T0 : List W := [⟨word76,0,0,0,3⟩,⟨(projectedInput 149 6),0,0,0,3⟩,⟨(projectedInput 149 5),0,0,0,3⟩,⟨(projectedInput 149 3),0,0,0,3⟩,⟨(projectedInput 149 1),0,0,0,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z149T0 : projectedTest projectionSeed 149 4 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z149T0 0 0 word76 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z149T1 : projectedTest projectionSeed 149 4 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z149T0 0 0 word76 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z149 : Floor projectionSeed 149 5 1 :=
  recoverFloor 149 4 (by decide +kernel) (wheelBounds_ok (149,5) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z149T0 calcProjectionOr2Z149T1

private def wsProjectionOr2Z165T0 : List W := [⟨word77,0,0,0,3⟩,⟨(projectedInput 165 6),0,0,0,3⟩,⟨(projectedInput 165 4),0,0,0,3⟩,⟨(projectedInput 165 3),0,0,0,3⟩,⟨(projectedInput 165 1),0,0,0,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z165T0 : projectedTest projectionSeed 165 4 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z165T0 0 0 word77 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z165T1 : projectedTest projectionSeed 165 4 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z165T0 0 0 word77 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z165 : Floor projectionSeed 165 5 1 :=
  recoverFloor 165 4 (by decide +kernel) (wheelBounds_ok (165,5) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z165T0 calcProjectionOr2Z165T1

private def wsProjectionOr2Z166T0 : List W := [⟨word78,0,0,0,3⟩,⟨(projectedInput 166 6),0,0,0,3⟩,⟨(projectedInput 166 4),0,0,0,3⟩,⟨(projectedInput 166 3),0,0,0,3⟩,⟨(projectedInput 166 0),0,0,0,3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z166T0 : projectedTest projectionSeed 166 4 0 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z166T0 0 0 word78 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma calcProjectionOr2Z166T1 : projectedTest projectionSeed 166 4 1 = false := by
  exact checkFrozenProjection _ _ _ _ wsProjectionOr2Z166T0 0 0 word78 rfl rfl rfl rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma boundProjectionOr2Z166 : Floor projectionSeed 166 5 1 :=
  recoverFloor 166 4 (by decide +kernel) (wheelBounds_ok (166,5) (by decide +kernel)) (by decide) (by decide +kernel) calcProjectionOr2Z166T0 calcProjectionOr2Z166T1

def cutsStrongOr2 : List Nat := [5, 6, 20, 36, 21, 37, 38, 133, 164, 39, 53, 149, 165, 166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma betterStrongOr2 : ∀ e ∈ projectionSeed.table, e.1 ∈ cutsStrongOr2 → Floor projectionSeed e.1 (e.2+1) 1 := by
  have eqs : projectionSeed.table.filter (fun p => decide (p.1 ∈ cutsStrongOr2)) = [(5, 9), (6, 9), (20, 9), (36, 9), (21, 7), (37, 7), (38, 7), (133, 6), (164, 6), (39, 4), (53, 4), (149, 4), (165, 4), (166, 4)] := by decide +kernel
  intro e he hz
  have hmem : e ∈ projectionSeed.table.filter (fun p => decide (p.1 ∈ cutsStrongOr2)) := List.mem_filter.mpr ⟨he,by simpa using hz⟩
  rw [eqs] at hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact boundProjectionOr2Z5
  · exact boundProjectionOr2Z6
  · exact boundProjectionOr2Z20
  · exact boundProjectionOr2Z36
  · exact boundProjectionOr2Z21
  · exact boundProjectionOr2Z37
  · exact boundProjectionOr2Z38
  · exact boundProjectionOr2Z133
  · exact boundProjectionOr2Z164
  · exact boundProjectionOr2Z39
  · exact boundProjectionOr2Z53
  · exact boundProjectionOr2Z149
  · exact boundProjectionOr2Z165
  · exact boundProjectionOr2Z166

open BinarySearch BinarySearch.Seeded
def FilteredOr2Allowed : List Nat := [word28,word37,word38,word39,word40,word41,word42,word43,word44,word45,word26,word28,word28,(((projectedInput 4 3) ||| (projectedInput 4 6)) &&& (projectedInput 4 0)),(((projectedInput 4 0) ||| (projectedInput 4 3)) ||| (projectedInput 4 6)),(((projectedInput 4 3) ||| (projectedInput 4 6)) &&& (projectedInput 4 1)),(((projectedInput 4 1) ||| (projectedInput 4 3)) ||| (projectedInput 4 6)),0,word28,word15,word28,(((projectedInput 4 3) ||| (projectedInput 4 6)) &&& (projectedInput 4 4)),(((projectedInput 4 3) ||| (projectedInput 4 4)) ||| (projectedInput 4 6)),(((projectedInput 4 3) ||| (projectedInput 4 6)) &&& (projectedInput 4 5)),(((projectedInput 4 3) ||| (projectedInput 4 5)) ||| (projectedInput 4 6)),word12,word28,(((projectedInput 4 3) ||| (projectedInput 4 6)) &&& (projectedInput 4 7)),word102]
def FilteredOr2Wires : List W := [⟨word17,word5,0,word5,3⟩,⟨word28,word60,0,word60,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
abbrev FilteredOr2Init := avl (PZ (boosted projectionSeed cutsStrongOr2)) (mz 4) projectionSeed.sources
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FilteredOr2Only : orderedInitials projectionSeed.sources (projectionSeed.word &&& mz 4) (boosted projectionSeed cutsStrongOr2) 4 13 1 = [FilteredOr2Init] := rfl
def FilteredOr2Test (h ph : Nat) : Prop := ((word29 &&& word0) == word0 && filteredTop FilteredOr0Ban FilteredOr2Allowed word1 word2 word0 13 h ph 13 1 word29 FilteredOr2Wires) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FilteredOr2Bridge (h ph : Nat) (p : FilteredOr2Test h ph) : ∀ v ∈ orderedInitials projectionSeed.sources (projectionSeed.word &&& mz 4) (boosted projectionSeed cutsStrongOr2) 4 13 1, filteredBucket originalInputs (seedPairs projectionSeed 2) projectionSeed.sources (projectionSeed.word &&& mz 4) (boosted projectionSeed cutsStrongOr2) 4 13 1 h ph v = false := by
  rw [FilteredOr2Only]
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  rw [show originalInputs = FilteredOr0Ban from rfl]
  exact frozenFilteredBucket (aa := FilteredOr2Allowed) (ws := FilteredOr2Wires) (l := word1) (m := word2) (g := word0) (z := word29) rfl rfl rfl rfl rfl rfl p

def childrenFilteredOr2B8 := filteredCandidates word1 word2 word0 13 1 word29 (2^37) FilteredOr2Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr2B8 : ∀ f, firstProbe word1 word2 word0 13 (2^37) 1 word29 FilteredOr2Wires (SignFront.skipDone f childrenFilteredOr2B8) = false := by intro f; rfl

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr2B8 : FilteredOr2Test (2^37) 0 := by
  have joined : childrenFilteredOr2B8.all (filteredLeaf FilteredOr0Ban FilteredOr2Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr2B8 (filteredLeaf FilteredOr0Ban FilteredOr2Allowed word1 word2 word0 13) 5 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr2Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := (2^37)) (t := 1) (z := word29) (v := FilteredOr2Wires) childrenFilteredOr2B8 coverFilteredOr2B8 joined)

def childrenFilteredOr2B9 := filteredCandidates word1 word2 word0 13 1 word29 (2^39) FilteredOr2Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr2B9 : ∀ f, firstProbe word1 word2 word0 13 (2^39) 1 word29 FilteredOr2Wires (SignFront.skipDone f childrenFilteredOr2B9) = false := by intro f; rfl

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr2B9 : FilteredOr2Test (2^39) 0 := by
  have joined : childrenFilteredOr2B9.all (filteredLeaf FilteredOr0Ban FilteredOr2Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr2B9 (filteredLeaf FilteredOr0Ban FilteredOr2Allowed word1 word2 word0 13) 2 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr2Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := (2^39)) (t := 1) (z := word29) (v := FilteredOr2Wires) childrenFilteredOr2B9 coverFilteredOr2B9 joined)

def childrenFilteredOr2B16 := filteredCandidates word1 word2 word0 13 1 word29 (2^86) FilteredOr2Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr2B16 : ∀ f, firstProbe word1 word2 word0 13 (2^86) 1 word29 FilteredOr2Wires (SignFront.skipDone f childrenFilteredOr2B16) = false := by intro f; rfl

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr2B16 : FilteredOr2Test (2^86) 0 := by
  have joined : childrenFilteredOr2B16.all (filteredLeaf FilteredOr0Ban FilteredOr2Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr2B16 (filteredLeaf FilteredOr0Ban FilteredOr2Allowed word1 word2 word0 13) 2 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr2Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := (2^86)) (t := 1) (z := word29) (v := FilteredOr2Wires) childrenFilteredOr2B16 coverFilteredOr2B16 joined)

def FilteredOr2Bands : List (Nat × Nat) := [(word103,1),(16,0),(64,0),(524288,0),((2^21),0),((2^22),0),((2^24),0),((2^35),0),((2^37),0),((2^39),0),(word13,0),((2^52),0),(word19,0),(0x400000000000000000,0),((2^75),0),((2^77),0),((2^86),0),((2^88),0),((2^90),0),((2^92),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allFilteredOr2 : ∀ p ∈ FilteredOr2Bands, FilteredOr2Test p.1 p.2 := by
  intro p hp
  simp only [FilteredOr2Bands,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · exact fixedFilteredOr2B8
  · exact fixedFilteredOr2B9
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · exact fixedFilteredOr2B16
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr2Test; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma certFilteredOr2 : ¬ Steps mask target 13 1 (insert (op true (input 2) (input 5)) base) := by
  refine signedFilteredSeed 2 true 2 5 ?_ originalNegativesChecked (boosted projectionSeed cutsStrongOr2) (by decide +kernel) ?_ FilteredOr2Bands (by decide +kernel) ?_
  · intro d i prior
    cases d with
    | false => exact initialAndChecked i
    | true =>
      have bound : i.val < 2 := prior.resolve_left (by decide)
      fin_cases i
      · exact certFilteredOr0
      · exact certFilteredOr1
      · norm_num at bound
      · norm_num at bound
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    dsimp only
    split
    · exact betterStrongOr2 p hp ‹_›
    · exact tableSound projectionSeed p hp
  · intro p hp
    exact FilteredOr2Bridge p.1 p.2 (allFilteredOr2 p hp)

open BinarySearch BinarySearch.Seeded
def FilteredOr3Allowed : List Nat := [word26,word26,word26,(((projectedInput 4 6) ||| (projectedInput 4 7)) &&& (projectedInput 4 0)),(((projectedInput 4 0) ||| (projectedInput 4 6)) ||| (projectedInput 4 7)),(((projectedInput 4 6) ||| (projectedInput 4 7)) &&& (projectedInput 4 1)),(((projectedInput 4 1) ||| (projectedInput 4 6)) ||| (projectedInput 4 7)),0,word26,(((projectedInput 4 6) ||| (projectedInput 4 7)) &&& (projectedInput 4 3)),word102,(((projectedInput 4 6) ||| (projectedInput 4 7)) &&& (projectedInput 4 4)),(((projectedInput 4 4) ||| (projectedInput 4 6)) ||| (projectedInput 4 7)),(((projectedInput 4 6) ||| (projectedInput 4 7)) &&& (projectedInput 4 5)),(((projectedInput 4 5) ||| (projectedInput 4 6)) ||| (projectedInput 4 7)),word12,word26,word17,word26]
def FilteredOr3Wires : List W := [⟨word26,word61,0,word61,3⟩,⟨word17,word5,0,word5,3⟩,⟨word12,word3,0,word3,3⟩,⟨word16,word6,0,word6,3⟩,⟨word18,word7,0,word7,3⟩,⟨word14,word4,0,word4,3⟩,⟨word15,word8,0,word8,3⟩,⟨word11,word9,0,word9,3⟩]
abbrev FilteredOr3Init := avl (PZ (Seed.binary true 5 6).table) (mz 4) (Seed.binary true 5 6).sources
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FilteredOr3Only : orderedInitials (Seed.binary true 5 6).sources ((Seed.binary true 5 6).word &&& mz 4) (Seed.binary true 5 6).table 4 13 1 = [FilteredOr3Init] := rfl
def FilteredOr3Test (h ph : Nat) : Prop := ((word33 &&& word0) == word0 && filteredTop FilteredOr0Ban FilteredOr3Allowed word1 word2 word0 13 h ph 13 1 word33 FilteredOr3Wires) = false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FilteredOr3Bridge (h ph : Nat) (p : FilteredOr3Test h ph) : ∀ v ∈ orderedInitials (Seed.binary true 5 6).sources ((Seed.binary true 5 6).word &&& mz 4) (Seed.binary true 5 6).table 4 13 1, filteredBucket originalInputs (seedPairs (Seed.binary true 5 6) 3) (Seed.binary true 5 6).sources ((Seed.binary true 5 6).word &&& mz 4) (Seed.binary true 5 6).table 4 13 1 h ph v = false := by
  rw [FilteredOr3Only]
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  rw [show originalInputs = FilteredOr0Ban from rfl]
  exact frozenFilteredBucket (aa := FilteredOr3Allowed) (ws := FilteredOr3Wires) (l := word1) (m := word2) (g := word0) (z := word33) rfl rfl rfl rfl rfl rfl p

def childrenFilteredOr3Part14 := filteredCandidates word1 word2 word0 13 1 word33 0x200000000000000000 FilteredOr3Wires
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coverFilteredOr3Part14 : ∀ f, firstProbe word1 word2 word0 13 0x200000000000000000 1 word33 FilteredOr3Wires (SignFront.skipDone f childrenFilteredOr3Part14) = false := by intro f; rfl

open BinarySearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fixedFilteredOr3Part14 : FilteredOr3Test 0x200000000000000000 0 := by
  have joined : childrenFilteredOr3Part14.all (filteredLeaf FilteredOr0Ban FilteredOr3Allowed word1 word2 word0 13) = true := by
    refine SignFront.chunkJoin 1 childrenFilteredOr3Part14 (filteredLeaf FilteredOr0Ban FilteredOr3Allowed word1 word2 word0 13) 8 (by decide +kernel) ?_
    intro i hi
    simp only [Nat.mul_one]
    interval_cases i
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  exact filteredGuardFalse _ _ (finishFiltered (ban := FilteredOr0Ban) (allowed := FilteredOr3Allowed) (l := word1) (m := word2) (g := word0) (K := 13) (H := 0x200000000000000000) (t := 1) (z := word33) (v := FilteredOr3Wires) childrenFilteredOr3Part14 coverFilteredOr3Part14 joined)

def FilteredOr3Bands : List (Nat × Nat) := [(word104,1),(16,0),(64,0),((2^21),0),((2^22),0),((2^24),0),((2^25),0),((2^36),0),((2^37),0),((2^39),0),(word13,0),((2^51),0),(word19,0),((2^67),0),(0x200000000000000000,0),(0x400000000000000000,0),((2^75),0),((2^77),0),((2^84),0),((2^86),0),((2^88),0),((2^92),0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allFilteredOr3 : ∀ p ∈ FilteredOr3Bands, FilteredOr3Test p.1 p.2 := by
  intro p hp
  simp only [FilteredOr3Bands,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · exact fixedFilteredOr3Part14
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel
  · as_aux_lemma => unfold FilteredOr3Test; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma certFilteredOr3 : ¬ Steps mask target 13 1 (insert (op true (input 5) (input 6)) base) := by
  refine signedFilteredSeed 3 true 5 6 ?_ originalNegativesChecked (Seed.binary true 5 6).table (by decide +kernel) ?_ FilteredOr3Bands (by decide +kernel) ?_
  · intro d i prior
    cases d with
    | false => exact initialAndChecked i
    | true =>
      have bound : i.val < 3 := prior.resolve_left (by decide)
      fin_cases i
      · exact certFilteredOr0
      · exact certFilteredOr1
      · exact certFilteredOr2
      · norm_num at bound
  · exact tableSound (Seed.binary true 5 6)
  · intro p hp
    exact FilteredOr3Bridge p.1 p.2 (allFilteredOr3 p hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem filteredPinned : HasGrade 1 (4,14) := by
  refine tenCasesGiveGrade ?_ originalNegativesChecked
  intro d j
  cases d with
  | false => exact initialAndChecked j
  | true =>
    fin_cases j
    · exact certFilteredOr0
    · exact certFilteredOr1
    · exact certFilteredOr2
    · exact certFilteredOr3
end PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small
theorem PEqualNP.Outside.L_meta_52180 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := PEqualNP.Outside.L_meta_52180.Semantic.finishFromPinned PEqualNP.Outside.L_meta_52180.PinnedFirstGateOrbits.Small.filteredPinned
