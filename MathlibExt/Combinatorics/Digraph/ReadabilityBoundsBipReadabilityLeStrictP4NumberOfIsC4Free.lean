/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ReadabilityBounds

/-!
# Readability of `C₄`-free graphs: the upper bound

For a `C₄`-free relation on finite vertex types, `bipReadability` is at most
`strictP4Number`. The proof realizes a strict decomposition by processing edges in increasing
weight, then pads the labels to the decomposition size.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.2 and Lemma 3.3.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

universe u

private structure Realizes {S P α : Type u} (R : S → P → Prop) (w : S → P → ℕ)
    (ls : S → List α) (lp : P → List α) : Prop where
  edge : ∀ s p, R s p → OverlapsBy (ls s) (lp p) (w s p)
  sound : ∀ s p i, OverlapsBy (ls s) (lp p) i → R s p ∧ w s p ≤ i
  left_max : ∀ s, (ls s).length = 0 ∨ ∃ p, R s p ∧ w s p = (ls s).length
  right_max : ∀ p, (lp p).length = 0 ∨ ∃ s, R s p ∧ w s p = (lp p).length

private theorem overlap_index {α : Type*} {X Y : List α} {i j : ℕ}
    (h : OverlapsBy X Y i) (hj : j < i) : X[X.length - i + j]? = Y[j]? := by
  have e := congrArg (fun l : List α => l[j]?) h.2.2.2
  simpa only [List.getElem?_drop, List.getElem?_take, ite_eq_left hj] using e

private theorem overlaps_left_short {α : Type*} {A X Y : List α} {i : ℕ}
    (hi : i ≤ X.length) : OverlapsBy (A ++ X) Y i ↔ OverlapsBy X Y i := by
  unfold OverlapsBy
  have e : (A ++ X).drop ((A ++ X).length - i) = X.drop (X.length - i) := by
    rw [List.length_append, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1
    omega
  rw [e, List.length_append]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> exact ⟨h0, by omega, h2, h3⟩

private theorem overlaps_right_short {α : Type*} {X Y B : List α} {i : ℕ}
    (hi : i ≤ Y.length) : OverlapsBy X (Y ++ B) i ↔ OverlapsBy X Y i := by
  unfold OverlapsBy
  have e : (Y ++ B).take i = Y.take i := by
    rw [List.take_append, Nat.sub_eq_zero_of_le hi, List.take_zero, List.append_nil]
  rw [e, List.length_append]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> exact ⟨h0, h1, by omega, h3⟩

private theorem inr_not_mem_map {α : Type*} (X : List α) (j : ℕ) :
    Sum.inr j ∉ X.map (Sum.inl : α → α ⊕ ℕ) := by
  simp

private theorem fresh_at {α : Type*} (X Y : List α) (c j : ℕ) (hj : j < c) :
    (Y.map Sum.inl ++ (List.range c).map Sum.inr ++ X.map Sum.inl)[Y.length + j]? =
      some (Sum.inr j : α ⊕ ℕ) := by
  rw [List.append_assoc, List.getElem?_append_right (by simp only [List.length_map]; omega),
    List.length_map,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simp; omega),
    List.getElem?_map, List.getElem?_range hj]
  rfl

private theorem fresh_only {α : Type*} (X Y : List α) (c j q : ℕ)
    (h : (Y.map Sum.inl ++ (List.range c).map Sum.inr ++ X.map Sum.inl)[q]? =
      some (Sum.inr j : α ⊕ ℕ)) : q = Y.length + j := by
  by_cases hY : q < Y.length
  · rw [List.append_assoc, List.getElem?_append_left (by simpa using hY)] at h
    exact False.elim (inr_not_mem_map Y j (List.mem_of_getElem? h))
  · rw [List.append_assoc, List.getElem?_append_right (by simp only [List.length_map]; omega),
      List.length_map] at h
    by_cases hc : q - Y.length < c
    · rw [List.getElem?_append_left (by simpa using hc), List.getElem?_map,
        List.getElem?_range hc] at h
      simp only [Option.map_some, Option.some.injEq, Sum.inr.injEq] at h
      omega
    · rw [List.getElem?_append_right
        (by simp only [List.length_map, List.length_range]; omega), List.length_map,
        List.length_range] at h
      exact False.elim (inr_not_mem_map X j (List.mem_of_getElem? h))

private theorem fresh_left {α : Type*} (X Y Z : List α) {c i : ℕ} (hc : 0 < c) :
    OverlapsBy (Y.map Sum.inl ++ (List.range c).map Sum.inr ++ X.map Sum.inl)
      (Z.map Sum.inl) i ↔ OverlapsBy X Z i := by
  have hl : (Y.map (Sum.inl : α → α ⊕ ℕ) ++ (List.range c).map Sum.inr ++
      X.map Sum.inl).length = Y.length + c + X.length := by simp [Nat.add_assoc]
  by_cases hi : i ≤ X.length
  · rw [overlaps_left_short (by simpa using hi), overlapsBy_map_iff Sum.inl_injective]
  · constructor
    · intro h
      have hj : i - X.length - 1 < i := by omega
      have e := overlap_index h hj
      rw [hl, show Y.length + c + X.length - i + (i - X.length - 1) =
          Y.length + (c - 1) by have := h.le_left; rw [hl] at this; omega,
        fresh_at X Y c (c - 1) (by omega)] at e
      exact False.elim (inr_not_mem_map Z (c - 1) (List.mem_of_getElem? e.symm))
    · intro h
      exact False.elim (hi h.le_left)

private theorem fresh_right {α : Type*} (X Y Z : List α) {c i : ℕ} (hc : 0 < c) :
    OverlapsBy (Z.map Sum.inl)
      (Y.map Sum.inl ++ (List.range c).map Sum.inr ++ X.map Sum.inl) i ↔
      OverlapsBy Z Y i := by
  by_cases hi : i ≤ Y.length
  · rw [List.append_assoc, overlaps_right_short (by simpa using hi),
      overlapsBy_map_iff Sum.inl_injective]
  · constructor
    · intro h
      have e := overlap_index h (show Y.length < i by omega)
      rw [show Y.length = Y.length + 0 by omega, fresh_at X Y c 0 hc] at e
      exact False.elim (inr_not_mem_map Z 0 (List.mem_of_getElem? e))
    · intro h
      exact False.elim (hi h.le_right)

private theorem fresh_self {α : Type*} (X Y : List α) {c i : ℕ} (hc : 0 < c)
    (h : OverlapsBy (Y.map Sum.inl ++ (List.range c).map Sum.inr ++ X.map Sum.inl)
      (Y.map Sum.inl ++ (List.range c).map Sum.inr ++ X.map Sum.inl) i) :
    i = Y.length + c + X.length ∨ OverlapsBy X Y i := by
  have hl : (Y.map (Sum.inl : α → α ⊕ ℕ) ++ (List.range c).map Sum.inr ++
      X.map Sum.inl).length = Y.length + c + X.length := by simp [Nat.add_assoc]
  by_cases hi : i ≤ X.length
  · have h' := (overlaps_left_short (by simpa using hi)).mp h
    by_cases hiY : i ≤ Y.length
    · right
      rw [List.append_assoc] at h'
      exact (overlapsBy_map_iff Sum.inl_injective).mp
        ((overlaps_right_short (by simpa using hiY)).mp h')
    · have e := overlap_index h' (show Y.length < i by omega)
      rw [show Y.length = Y.length + 0 by omega, fresh_at X Y c 0 hc] at e
      exact False.elim (inr_not_mem_map X 0 (List.mem_of_getElem? e))
  · left
    have hj : i - X.length - 1 < i := by omega
    have e := overlap_index h hj
    rw [hl, show Y.length + c + X.length - i + (i - X.length - 1) =
        Y.length + (c - 1) by have := h.le_left; rw [hl] at this; omega,
      fresh_at X Y c (c - 1) (by omega)] at e
    have := fresh_only X Y c (c - 1) (i - X.length - 1) e.symm
    omega

private theorem fresh_add {S P α : Type u} {Q : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : Realizes Q w ls lp) (u : S) (v : P)
    (hnot : ¬ Q u v) (hn : 0 < w u v) (hsum : (ls u).length + (lp v).length < w u v) :
    ∃ (β : Type u) (ls' : S → List β) (lp' : P → List β),
      Realizes (fun s p => Q s p ∨ s = u ∧ p = v) w ls' lp' := by
  classical
  let c := w u v - (ls u).length - (lp v).length
  have hc : 0 < c := by dsimp [c]; omega
  let T : List (α ⊕ ℕ) := (lp v).map Sum.inl ++ (List.range c).map Sum.inr ++
    (ls u).map Sum.inl
  have hT : T.length = w u v := by
    simp only [T, List.length_append, List.length_map, List.length_range]
    dsimp [c]
    omega
  let ls' : S → List (α ⊕ ℕ) := fun s => if s = u then T else (ls s).map Sum.inl
  let lp' : P → List (α ⊕ ℕ) := fun p => if p = v then T else (lp p).map Sum.inl
  refine ⟨α ⊕ ℕ, ls', lp', ?_⟩
  constructor
  · intro s p he
    rcases he with he | ⟨rfl, rfl⟩
    · by_cases hs : s = u
      · subst s
        have hp : p ≠ v := fun e => hnot (e ▸ he)
        simp only [ls', lp', ite_eq_left, ite_eq_right hp]
        exact (fresh_left (ls u) (lp v) (lp p) hc).mpr (h.edge u p he)
      · by_cases hp : p = v
        · subst p
          simp only [ls', lp', ite_eq_right hs, ite_eq_left]
          exact (fresh_right (ls u) (lp v) (ls s) hc).mpr (h.edge s v he)
        · simp only [ls', lp', ite_eq_right hs, ite_eq_right hp]
          exact (overlapsBy_map_iff Sum.inl_injective).mpr (h.edge s p he)
    · simp only [ls', lp', ite_eq_left]
      refine ⟨hn, by omega, by omega, ?_⟩
      rw [hT, Nat.sub_self, List.drop_zero, ← hT, List.take_length]
  · intro s p i ho
    by_cases hs : s = u
    · subst s
      by_cases hp : p = v
      · subst p
        simp only [ls', lp', ite_eq_left] at ho
        rcases fresh_self (ls u) (lp v) hc ho with hi | hi
        · have hiT : i = T.length := by simpa only [T, List.length_append,
            List.length_map, List.length_range, Nat.add_assoc] using hi
          have ei : i = w u v := hiT.trans hT
          exact ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩
        · exact False.elim (hnot (h.sound u v i hi).1)
      · simp only [ls', lp', ite_eq_left, ite_eq_right hp] at ho
        obtain ⟨he, hi⟩ := h.sound u p i ((fresh_left (ls u) (lp v) (lp p) hc).mp ho)
        exact ⟨Or.inl he, hi⟩
    · by_cases hp : p = v
      · subst p
        simp only [ls', lp', ite_eq_right hs, ite_eq_left] at ho
        obtain ⟨he, hi⟩ := h.sound s v i ((fresh_right (ls u) (lp v) (ls s) hc).mp ho)
        exact ⟨Or.inl he, hi⟩
      · simp only [ls', lp', ite_eq_right hs, ite_eq_right hp] at ho
        obtain ⟨he, hi⟩ := h.sound s p i ((overlapsBy_map_iff Sum.inl_injective).mp ho)
        exact ⟨Or.inl he, hi⟩
  · intro s
    by_cases hs : s = u
    · subst s
      exact Or.inr ⟨v, Or.inr ⟨rfl, rfl⟩, by simp only [ls', ite_eq_left, hT]⟩
    · simp only [ls', ite_eq_right hs, List.length_map]
      rcases h.left_max s with hz | ⟨p, hp, he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨p, Or.inl hp, he⟩
  · intro p
    by_cases hp : p = v
    · subst p
      exact Or.inr ⟨u, Or.inr ⟨rfl, rfl⟩, by simp only [lp', ite_eq_left, hT]⟩
    · simp only [lp', ite_eq_right hp, List.length_map]
      rcases h.right_max p with hz | ⟨s, hs, he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨s, Or.inl hs, he⟩

private theorem zero_left_add {S P α : Type u} {Q : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : Realizes Q w ls lp) (u : S) (v : P)
    (hn : 0 < w u v) (hz : (ls u).length = 0) (hv : (lp v).length = w u v)
    (hmax : ∀ s p, Q s p → w s p ≤ w u v)
    (hrule : SatisfiesP4Rule (fun s p => Q s p ∨ s = u ∧ p = v) w) :
    ∃ (β : Type u) (ls' : S → List β) (lp' : P → List β),
      Realizes (fun s p => Q s p ∨ s = u ∧ p = v) w ls' lp' := by
  classical
  have hu : ∀ p, ¬ Q u p := by
    intro p he
    have ho := h.edge u p he
    have := ho.le_left
    rw [hz] at this
    have := ho.pos
    omega
  obtain ⟨u', he, hw⟩ : ∃ s, Q s v ∧ w s v = w u v := by
    rcases h.right_max v with h0 | ⟨s, he, hw⟩
    · omega
    · exact ⟨s, he, hw.trans hv⟩
  have hlen : (ls u').length = w u v := by
    have ho := h.edge u' v he
    rcases h.left_max u' with h0 | ⟨p, hp, hlen⟩
    · have := ho.le_left; omega
    · have := hmax u' p hp
      have := ho.le_left
      omega
  have eqLabel : ls u' = lp v := by
    have ho := (h.edge u' v he).2.2.2
    rw [hlen, hw, Nat.sub_self, List.drop_zero, ← hv, List.take_length] at ho
    exact ho
  let ls' : S → List α := fun s => if s = u then lp v else ls s
  refine ⟨α, ls', lp, ?_⟩
  constructor
  · intro s p he'
    rcases he' with he' | ⟨rfl, rfl⟩
    · have hs : s ≠ u := by rintro rfl; exact hu p he'
      simpa only [ls', ite_eq_right hs] using h.edge s p he'
    · simp only [ls', ite_eq_left]
      refine ⟨hn, by omega, by omega, ?_⟩
      rw [hv, Nat.sub_self, List.drop_zero, ← hv, List.take_length]
  · intro s p i ho
    by_cases hs : s = u
    · subst s
      simp only [ls', ite_eq_left] at ho
      rw [← eqLabel] at ho
      obtain ⟨hep, hi⟩ := h.sound u' p i ho
      have hp : p = v := by
        by_contra hp
        have hnot : ¬ (Q u p ∨ u = u ∧ p = v) := by
          rintro (he' | ⟨_, he'⟩)
          · exact hu p he'
          · exact hp he'
        have pos := (h.edge u' p hep).pos
        have hh := hrule u' u p v (Or.inl hep) (Or.inl he)
          (Or.inr ⟨rfl, rfl⟩) hnot (max_le (by rw [hw]; exact hmax u' p hep) (by rw [hw]))
        omega
      subst p
      exact ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩
    · simp only [ls', ite_eq_right hs] at ho
      obtain ⟨he', hi⟩ := h.sound s p i ho
      exact ⟨Or.inl he', hi⟩
  · intro s
    by_cases hs : s = u
    · subst s
      exact Or.inr ⟨v, Or.inr ⟨rfl, rfl⟩, by simp only [ls', ite_eq_left, hv]⟩
    · simp only [ls', ite_eq_right hs]
      rcases h.left_max s with h0 | ⟨p, he', hw'⟩
      · exact Or.inl h0
      · exact Or.inr ⟨p, Or.inl he', hw'⟩
  · intro p
    rcases h.right_max p with h0 | ⟨s, he', hw'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨s, Or.inl he', hw'⟩

private theorem overlap_reverse {α : Type*} {X Y : List α} {i : ℕ} :
    OverlapsBy Y.reverse X.reverse i ↔ OverlapsBy X Y i := by
  unfold OverlapsBy
  simp only [List.length_reverse, List.drop_reverse, List.take_reverse]
  by_cases hi : i ≤ Y.length
  · rw [Nat.sub_sub_self hi, List.reverse_inj]
    tauto
  · constructor
    · rintro ⟨_, h1, _, _⟩
      exact False.elim (hi h1)
    · rintro ⟨_, _, h2, _⟩
      exact False.elim (hi h2)

private theorem transpose_realizes {S P α : Type u} {R : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : Realizes R w ls lp) :
    Realizes (fun p s => R s p) (fun p s => w s p)
      (fun p => (lp p).reverse) (fun s => (ls s).reverse) := by
  constructor
  · intro p s he
    exact overlap_reverse.mpr (h.edge s p he)
  · intro p s i ho
    exact h.sound s p i (overlap_reverse.mp ho)
  · simpa only [List.length_reverse] using h.right_max
  · simpa only [List.length_reverse] using h.left_max

private theorem transpose_strict {S P : Type*} {R : S → P → Prop} {w : S → P → ℕ}
    (h : SatisfiesStrictP4Rule R w) :
    SatisfiesStrictP4Rule (fun p s => R s p) (fun p s => w s p) := by
  intro p p' s s' h1 h2 h3 h4 hm
  simpa only [Nat.add_comm] using h s' s p' p h3 h2 h1 h4
    (by simpa only [max_comm] using hm)

private theorem weak_of_strict {S P : Type*} {R : S → P → Prop} {w : S → P → ℕ}
    (h : SatisfiesStrictP4Rule R w) : SatisfiesP4Rule R w :=
  fun a b c d h₁ h₂ h₃ h₄ hm => (h a b c d h₁ h₂ h₃ h₄ hm).le

private theorem add_labels {S P α : Type u} {Q : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} (h : Realizes Q w ls lp) (u : S) (v : P)
    (hnot : ¬ Q u v) (hn : 0 < w u v) (hmax : ∀ s p, Q s p → w s p ≤ w u v)
    (hC : IsC4Free (fun s p => Q s p ∨ s = u ∧ p = v))
    (hstrict : SatisfiesStrictP4Rule (fun s p => Q s p ∨ s = u ∧ p = v) w) :
    ∃ (β : Type u) (ls' : S → List β) (lp' : P → List β),
      Realizes (fun s p => Q s p ∨ s = u ∧ p = v) w ls' lp' := by
  have ha : (ls u).length ≤ w u v := by
    rcases h.left_max u with hz | ⟨p, he, hw⟩
    · omega
    · rw [← hw]; exact hmax u p he
  have hb : (lp v).length ≤ w u v := by
    rcases h.right_max v with hz | ⟨s, he, hw⟩
    · omega
    · rw [← hw]; exact hmax s v he
  by_cases hsum : (ls u).length + (lp v).length < w u v
  · exact fresh_add h u v hnot hn hsum
  · have hz : (ls u).length = 0 ∨ (lp v).length = 0 := by
      by_contra hz
      obtain ⟨p, hep, hwp⟩ := (h.left_max u).resolve_left (by tauto)
      obtain ⟨s, hes, hws⟩ := (h.right_max v).resolve_left (by tauto)
      have hs : u ≠ s := by rintro rfl; exact hnot hes
      have hp : p ≠ v := by rintro rfl; exact hnot hep
      have hmissing : ¬ (Q s p ∨ s = u ∧ p = v) := by
        intro he
        exact hC u s p v hs hp (Or.inl hep) (Or.inr ⟨rfl, rfl⟩) he (Or.inl hes)
      have hh := hstrict u s p v (Or.inl hep) (Or.inr ⟨rfl, rfl⟩) (Or.inl hes)
        hmissing (max_le (hmax u p hep) (hmax s v hes))
      omega
    rcases hz with hz | hz
    · exact zero_left_add h u v hn hz (by omega) hmax (weak_of_strict hstrict)
    · obtain ⟨β, a, b, hr⟩ := zero_left_add (transpose_realizes h) v u hn
        (by simpa only [List.length_reverse] using hz)
        (by simp only [List.length_reverse]; omega) (fun p s he => hmax s p he)
        (by simpa only [and_comm] using weak_of_strict (transpose_strict hstrict))
      exact ⟨β, (fun s => (b s).reverse), (fun p => (a p).reverse),
        by simpa only [and_comm] using transpose_realizes hr⟩

private theorem strict_restrict {S P : Type*} {R Q : S → P → Prop} {w : S → P → ℕ}
    (hC : IsC4Free R) (h : SatisfiesStrictP4Rule R w) (hQ : ∀ s p, Q s p → R s p) :
    SatisfiesStrictP4Rule Q w := by
  intro s s' p p' h1 h2 h3 h4 hm
  have hs : s ≠ s' := by rintro rfl; exact h4 h1
  have hp : p ≠ p' := by rintro rfl; exact h4 h3
  exact h s s' p p' (hQ s p h1) (hQ s p' h2) (hQ s' p' h3)
    (fun he => hC s s' p p' hs hp (hQ s p h1) (hQ s p' h2) he (hQ s' p' h3)) hm

-- Insert edges in nondecreasing weight order. The rule used by each construction must
-- persist after erasing edges; the construction itself only has to handle one new maximum.
private theorem realize_by_inserting {S P : Type u} (E : Finset (S × P)) (w : S → P → ℕ)
    (Good : (S → P → Prop) → Prop)
    (shrink : ∀ {R Q}, Good R → (∀ s p, Q s p → R s p) → Good Q)
    (grow : ∀ {Q : S → P → Prop} {α : Type u} {ls : S → List α} {lp : P → List α},
      Realizes Q w ls lp → ∀ u v, ¬ Q u v → 0 < w u v → (∀ s p, Q s p → w s p ≤ w u v) →
      Good (fun s p => Q s p ∨ s = u ∧ p = v) →
      ∃ (β : Type u) (a : S → List β) (b : P → List β),
        Realizes (fun s p => Q s p ∨ s = u ∧ p = v) w a b)
    (hpos : ∀ e ∈ E, 0 < w e.1 e.2) (good : Good (fun s p => (s, p) ∈ E)) :
    ∃ (α : Type u) (ls : S → List α) (lp : P → List α),
      Realizes (fun s p => (s, p) ∈ E) w ls lp := by
  classical
  revert hpos good
  refine Finset.strongInductionOn E ?_
  intro E ih hpos good
  by_cases hne : E.Nonempty
  · obtain ⟨⟨u, v⟩, he, hm⟩ := Finset.exists_max_image E (fun e => w e.1 e.2) hne
    let Q : S → P → Prop := fun s p => (s, p) ∈ E.erase (u, v)
    have hsub : ∀ s p, Q s p → (s, p) ∈ E := fun s p h => Finset.mem_of_mem_erase h
    obtain ⟨α, ls, lp, hl⟩ := ih (E.erase (u, v)) (Finset.erase_ssubset he)
      (fun e h => hpos e (Finset.mem_of_mem_erase h)) (shrink good hsub)
    have hN : (fun s p => Q s p ∨ s = u ∧ p = v) = (fun s p => (s, p) ∈ E) := by
      funext s p
      apply propext
      constructor
      · rintro (h | ⟨rfl, rfl⟩)
        · exact hsub s p h
        · exact he
      · intro h
        by_cases heq : (s, p) = (u, v)
        · exact Or.inr (Prod.mk.inj heq)
        · exact Or.inl (Finset.mem_erase.mpr ⟨heq, h⟩)
    obtain ⟨β, ls', lp', hl'⟩ := grow hl u v (by simp) (hpos (u, v) he)
      (fun s p h => hm (s, p) (hsub s p h)) (by rw [hN]; exact good)
    exact ⟨β, ls', lp', by rwa [hN] at hl'⟩
  · have hE : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst E
    refine ⟨S ⊕ P, (fun _ => []), (fun _ => []), ?_⟩
    constructor
    · intro s p he
      simp at he
    · intro s p i ho
      have := ho.pos
      have := ho.le_left
      simp only [List.length_nil] at this
      omega
    · intro s; exact Or.inl rfl
    · intro p; exact Or.inl rfl

private theorem exists_labels_finset {S P : Type u} (E : Finset (S × P))
    (w : S → P → ℕ) (hpos : ∀ e ∈ E, 0 < w e.1 e.2)
    (hC : IsC4Free (fun s p => (s, p) ∈ E))
    (hstrict : SatisfiesStrictP4Rule (fun s p => (s, p) ∈ E) w) :
    ∃ (α : Type u) (ls : S → List α) (lp : P → List α),
      Realizes (fun s p => (s, p) ∈ E) w ls lp := by
  apply realize_by_inserting E w (fun R => IsC4Free R ∧ SatisfiesStrictP4Rule R w) _ _ hpos
    ⟨hC, hstrict⟩
  · intro R Q h sub
    exact ⟨fun s t p q hs hp a b c d => h.1 s t p q hs hp (sub _ _ a) (sub _ _ b)
      (sub _ _ c) (sub _ _ d), strict_restrict h.1 h.2 sub⟩
  · intro Q α ls lp h u v hn hp hm good
    exact add_labels h u v hn hp hm good.1 good.2

private theorem pad_overlaps {α : Type*} (X Y : List α) {k i : ℕ}
    (hX : X.length ≤ k) (hY : Y.length ≤ k) :
    OverlapsBy (List.replicate (k - X.length) (Sum.inr 0 : α ⊕ ℕ) ++ X.map Sum.inl)
      (Y.map Sum.inl ++ List.replicate (k - Y.length) (Sum.inr 1)) i ↔ OverlapsBy X Y i := by
  have hLX : (List.replicate (k - X.length) (Sum.inr 0 : α ⊕ ℕ) ++
      X.map Sum.inl).length = k := by simp; omega
  have hLY : (Y.map (Sum.inl : α → α ⊕ ℕ) ++
      List.replicate (k - Y.length) (Sum.inr 1)).length = k := by simp; omega
  constructor
  · intro ho
    have hiX : i ≤ X.length := by
      by_contra hiX
      have e := overlap_index ho ho.pos
      have hi := ho.le_left
      rw [hLX] at hi
      rw [hLX, Nat.add_zero, List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate, ite_eq_left (by omega)] at e
      have hm := List.mem_of_getElem? e.symm
      simp at hm
    have hiY : i ≤ Y.length := by
      by_contra hiY
      have e := overlap_index ho (show i - 1 < i by have := ho.pos; omega)
      have hi := ho.le_right
      rw [hLY] at hi
      rw [List.getElem?_append_right (l₁ := Y.map (Sum.inl : α → α ⊕ ℕ))
        (by simp only [List.length_map]; omega),
        List.length_map, List.getElem?_replicate, ite_eq_left (by omega)] at e
      have hm := List.mem_of_getElem? e
      simp at hm
    rw [overlaps_left_short (by simpa only [List.length_map] using hiX),
      overlaps_right_short (by simpa only [List.length_map] using hiY),
      overlapsBy_map_iff Sum.inl_injective] at ho
    exact ho
  · intro ho
    exact (overlaps_left_short (by simpa only [List.length_map] using ho.le_left)).mpr
      ((overlaps_right_short (by simpa only [List.length_map] using ho.le_right)).mpr
        ((overlapsBy_map_iff Sum.inl_injective).mpr ho))

private theorem labeling_of_realizes {S P α : Type u} {R : S → P → Prop} {w : S → P → ℕ}
    {ls : S → List α} {lp : P → List α} {k : ℕ} (hdec : IsDecomposition R w k)
    (h : Realizes R w ls lp) :
    ∃ (β : Type u) (a : S → List β) (b : P → List β), IsBipOverlapLabeling R a b k := by
  have hs : ∀ s, (ls s).length ≤ k := by
    intro s
    rcases h.left_max s with hz | ⟨p, he, hw⟩
    · omega
    · rw [← hw]; exact (hdec s p he).2
  have hp : ∀ p, (lp p).length ≤ k := by
    intro p
    rcases h.right_max p with hz | ⟨s, he, hw⟩
    · omega
    · rw [← hw]; exact (hdec s p he).2
  let ls' : S → List (α ⊕ ℕ) := fun s => List.replicate (k - (ls s).length) (Sum.inr 0) ++
    (ls s).map Sum.inl
  let lp' : P → List (α ⊕ ℕ) := fun p => (lp p).map Sum.inl ++
    List.replicate (k - (lp p).length) (Sum.inr 1)
  refine ⟨α ⊕ ℕ, ls', lp', ?_, ?_, ?_⟩
  · intro s; simp only [ls', List.length_append, List.length_replicate, List.length_map];
      have := hs s; omega
  · intro p; simp only [lp', List.length_append, List.length_replicate, List.length_map];
      have := hp p; omega
  · intro s p
    rw [ov_pos_iff]
    constructor
    · intro he
      exact ⟨w s p, (pad_overlaps (ls s) (lp p) (hs s) (hp p)).mpr
        (h.edge s p he)⟩
    · rintro ⟨i, ho⟩
      exact (h.sound s p i ((pad_overlaps (ls s) (lp p) (hs s) (hp p)).mp ho)).1

private theorem exists_strict_labeling {S P : Type u} [Finite S] [Finite P]
    (R : S → P → Prop) (w : S → P → ℕ) (k : ℕ) (hdec : IsDecomposition R w k)
    (hC : IsC4Free R) (hstrict : SatisfiesStrictP4Rule R w) :
    ∃ (α : Type u) (ls : S → List α) (lp : P → List α), IsBipOverlapLabeling R ls lp k := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite P
  let E := Finset.univ.filter (fun e : S × P => R e.1 e.2)
  have hE : ∀ s p, (s, p) ∈ E ↔ R s p := by intro s p; simp [E]
  obtain ⟨α, ls, lp, h⟩ := exists_labels_finset E w
    (fun e he => (hdec e.1 e.2 ((hE e.1 e.2).mp he)).1)
    (by simpa only [hE] using hC) (by simpa only [hE] using hstrict)
  apply labeling_of_realizes hdec
  simpa only [hE] using h

private theorem strict_number_spec {S P : Type u} [Finite S] [Finite P]
    (R : S → P → Prop) :
    ∃ w, IsDecomposition R w (strictP4Number R) ∧ SatisfiesStrictP4Rule R w := by
  obtain ⟨α, ls, lp, h⟩ := bipReadability_spec R
  have hd := (isHUBDecomposition_ovDecomposition h).1
  have hp := satisfiesP4Rule_ovDecomposition h
  have hne : Set.Nonempty {k | ∃ w, IsDecomposition R w k ∧ SatisfiesStrictP4Rule R w} := by
    refine ⟨2 * bipReadability R, fun s p => 2 * ov (ls s) (lp p) - 1, ?_, ?_⟩
    · intro s p he
      have := hd s p he
      simp only at this ⊢
      omega
    · intro s s' p p' h1 h2 h3 h4 hm
      have h1' := (hd s p h1).1
      have h2' := (hd s p' h2).1
      have h3' := (hd s' p' h3).1
      simp only at hm h1' h2' h3' ⊢
      have hh := hp s s' p p' h1 h2 h3 h4 (by simp only; omega)
      simp only at hh
      omega
  exact Nat.sInf_mem hne

/-- **Readability of `C₄`-free graphs: the upper bound.**
Let `S` and `P` be finite and let `R : S → P → Prop` be `C₄`-free. Then
`bipReadability R ≤ strictP4Number R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.2 and Lemma 3.3. -/
public theorem bipReadability_le_strictP4Number_of_isC4Free {S P : Type u} [Finite S]
    [Finite P] (R : S → P → Prop) (hC : IsC4Free R) :
    bipReadability R ≤ strictP4Number R
    := by
  obtain ⟨w, hd, hp⟩ := strict_number_spec R
  obtain ⟨α, ls, lp, h⟩ := exists_strict_labeling R w (strictP4Number R) hd hC hp
  exact bipReadability_le h

end MathlibExt.Combinatorics.Digraph.OverlapReadability
