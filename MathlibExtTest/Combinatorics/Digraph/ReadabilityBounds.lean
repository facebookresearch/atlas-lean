/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ReadabilityBounds
import Mathlib.Tactic

/-!
# Tests for the `P₄` rules, distinctness and Hadamard graphs

Concrete checks of every definition of `MathlibExt.Combinatorics.Digraph.ReadabilityBounds`,
with positive and negative examples. The running example `p4` is the path
`v₀ - u₀ - v₁ - u₁` (every pair except `(u₁, v₀)` is an edge), whose only induced four-vertex
path has middle edge `u₀ v₁`.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Digraph.ReadabilityBounds

open MathlibExt.Combinatorics.Digraph.OverlapReadability

/-- The path `v₀ - u₀ - v₁ - u₁`. -/
def p4 : Fin 2 → Fin 2 → Prop := fun u v => ¬ (u = 1 ∧ v = 0)

instance : DecidableRel p4 := fun u v => by unfold p4; infer_instance

/-- The complete bipartite graph `K₂,₂`. -/
def k22 : Fin 2 → Fin 2 → Prop := fun _ _ => True

instance : DecidableRel k22 := fun u v => by unfold k22; infer_instance

/-- The perfect matching `u₀ v₀`, `u₁ v₁`. -/
def diag : Fin 2 → Fin 2 → Prop := fun u v => u = v

instance : DecidableRel diag := fun u v => by unfold diag; infer_instance

/-- Weights `2` on `u₀ v₀` and `1` elsewhere: the middle edge is not the heaviest. -/
def w211 : Fin 2 → Fin 2 → ℕ := fun u v => if u = 0 ∧ v = 0 then 2 else 1

/-- Weights `2` on the middle edge `u₀ v₁` and `1` elsewhere. -/
def w121 : Fin 2 → Fin 2 → ℕ := fun u v => if u = 0 ∧ v = 1 then 2 else 1

/-- Weights `3` on the middle edge `u₀ v₁` and `1` elsewhere. -/
def w131 : Fin 2 → Fin 2 → ℕ := fun u v => if u = 0 ∧ v = 1 then 3 else 1

/-- Weight `1` on the middle edge `u₀ v₁` and `2` on the two end edges. -/
def w212 : Fin 2 → Fin 2 → ℕ := fun u v => if u = 0 ∧ v = 1 then 1 else 2

/-! ### The `P₄` rules -/

example : SatisfiesP4Rule p4 w211 := by unfold SatisfiesP4Rule; decide
example : SatisfiesP4Rule p4 w121 := by unfold SatisfiesP4Rule; decide
example : SatisfiesP4Rule p4 w212 := by unfold SatisfiesP4Rule; decide
example : SatisfiesStrictP4Rule p4 w212 := by unfold SatisfiesStrictP4Rule; decide
example : ¬ SatisfiesP4Rule p4 (fun _ _ => 1) := by unfold SatisfiesP4Rule; decide
example : SatisfiesStrictP4Rule p4 w131 := by unfold SatisfiesStrictP4Rule; decide
example : SatisfiesStrictP4Rule p4 w211 := by unfold SatisfiesStrictP4Rule; decide
example : ¬ SatisfiesStrictP4Rule p4 w121 := by unfold SatisfiesStrictP4Rule; decide

/-- Every decomposition of size at most `1` of the path has all edge weights `1`. -/
theorem weights_one {w : Fin 2 → Fin 2 → ℕ} {k : ℕ} (hk : k ≤ 1) (h : IsDecomposition p4 w k) :
    w 0 0 = 1 ∧ w 0 1 = 1 ∧ w 1 1 = 1 := by
  have a := h 0 0 (by decide)
  have b := h 0 1 (by decide)
  have c := h 1 1 (by decide)
  omega

theorem p4Number_p4 : p4Number p4 = 2 := by
  have hmem : 2 ∈ {k | ∃ w, IsDecomposition p4 w k ∧ SatisfiesP4Rule p4 w} :=
    ⟨w211, by unfold IsDecomposition; decide, by unfold SatisfiesP4Rule; decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  change 2 ≤ p4Number p4
  obtain ⟨w, hdec, hp4⟩ : ∃ w, IsDecomposition p4 w (p4Number p4) ∧ SatisfiesP4Rule p4 w :=
    Nat.sInf_mem ⟨2, hmem⟩
  by_contra hlt
  obtain ⟨a, b, c⟩ := weights_one (by omega) hdec
  have := hp4 0 1 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [a, b, c] at this
  exact absurd (this (by norm_num)) (by norm_num)

theorem strictP4Number_p4 : strictP4Number p4 = 2 := by
  have hmem : 2 ∈ {k | ∃ w, IsDecomposition p4 w k ∧ SatisfiesStrictP4Rule p4 w} :=
    ⟨w211, by unfold IsDecomposition; decide, by unfold SatisfiesStrictP4Rule; decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  change 2 ≤ strictP4Number p4
  obtain ⟨w, hdec, hp4⟩ :
      ∃ w, IsDecomposition p4 w (strictP4Number p4) ∧ SatisfiesStrictP4Rule p4 w :=
    Nat.sInf_mem ⟨2, hmem⟩
  by_contra hlt
  obtain ⟨a, b, c⟩ := weights_one (by omega) hdec
  have := hp4 0 1 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [a, b, c] at this
  exact absurd (this (by norm_num)) (by norm_num)

example : p4Number p4 ≤ bipReadability p4 := p4Number_le_bipReadability p4

example : strictP4Number p4 < 2 * bipReadability p4 :=
  strictP4Number_lt_two_mul_bipReadability p4 ⟨0, 0, by decide⟩

/-- The path `v₀ - u₀ - v₁ - u₁ - v₂ - u₂` on six vertices: `u` is adjacent to `v` when
`v = u` or `v = u + 1`. -/
def p6 : Fin 3 → Fin 3 → Prop := fun u v => (v : ℕ) = u ∨ (v : ℕ) = u + 1

instance : DecidableRel p6 := fun u v => by unfold p6; infer_instance

/-- Weights `2, 1, 2, 1, 2` along the six-vertex path. -/
def w6 : Fin 3 → Fin 3 → ℕ := fun u v => if u = v then 2 else 1

/-- Weights `3, 1, 3, 1, 3` along the six-vertex path. -/
def w6s : Fin 3 → Fin 3 → ℕ := fun u v => if u = v then 3 else 1

theorem p4Number_p6 : p4Number p6 = 2 := by
  have hmem : 2 ∈ {k | ∃ w, IsDecomposition p6 w k ∧ SatisfiesP4Rule p6 w} :=
    ⟨w6, by unfold IsDecomposition; decide, by unfold SatisfiesP4Rule; decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  change 2 ≤ p4Number p6
  obtain ⟨w, hdec, hp4⟩ : ∃ w, IsDecomposition p6 w (p4Number p6) ∧ SatisfiesP4Rule p6 w :=
    Nat.sInf_mem ⟨2, hmem⟩
  by_contra hlt
  have a := hdec 0 0 (by decide)
  have b := hdec 0 1 (by decide)
  have c := hdec 1 1 (by decide)
  have := hp4 0 1 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [max_le_iff] at this
  omega

theorem strictP4Number_p6 : strictP4Number p6 = 3 := by
  have hmem : 3 ∈ {k | ∃ w, IsDecomposition p6 w k ∧ SatisfiesStrictP4Rule p6 w} :=
    ⟨w6s, by unfold IsDecomposition; decide, by unfold SatisfiesStrictP4Rule; decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  change 3 ≤ strictP4Number p6
  obtain ⟨w, hdec, hp4⟩ :
      ∃ w, IsDecomposition p6 w (strictP4Number p6) ∧ SatisfiesStrictP4Rule p6 w :=
    Nat.sInf_mem ⟨3, hmem⟩
  by_contra hlt
  have a := hdec 0 0 (by decide)
  have b := hdec 0 1 (by decide)
  have c := hdec 1 1 (by decide)
  have d := hdec 1 2 (by decide)
  have e := hdec 2 2 (by decide)
  have r1 := hp4 0 1 0 1 (by decide) (by decide) (by decide) (by decide)
  have r2 := hp4 1 2 1 2 (by decide) (by decide) (by decide) (by decide)
  have r3 := hp4 1 0 2 1 (by decide) (by decide) (by decide) (by decide)
  rw [max_le_iff] at r1 r2 r3
  omega

example : p4Number p6 < strictP4Number p6 := by rw [p4Number_p6, strictP4Number_p6]; norm_num

/-! ### Simple graph and `C₄`-freeness -/

example : (bipGraph p4).Adj (.inl 0) (.inr 0) :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨Sum.inl_ne_inr, Or.inl (by decide : p4 0 0)⟩

example : ¬ (bipGraph p4).Adj (.inl 1) (.inr 0) := fun h => by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨-, h | h⟩
  · exact (by decide : ¬ p4 1 0) h
  · exact (by decide : ¬ p4 1 0) h

example : ¬ (bipGraph p4).Adj (.inl 0) (.inl 1) := fun h => by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨-, h | h⟩ <;> exact h

example : IsC4Free p4 := by unfold IsC4Free; decide

example : ¬ IsC4Free k22 := fun h =>
  h 0 1 0 1 (by decide) (by decide) trivial trivial trivial trivial

/-! ### Distinctness and matchings -/

theorem distinctnessLeft_p4 : distinctnessLeft p4 0 1 = 1 := by
  have e1 : {v | p4 0 v ∧ ¬ p4 1 v} = {0} := by
    ext v; fin_cases v <;> simp [p4]
  have e2 : {v | p4 1 v ∧ ¬ p4 0 v} = ∅ := by
    ext v; fin_cases v <;> simp [p4]
  simp [distinctnessLeft, e1, e2]

theorem distinctnessRight_p4 : distinctnessRight p4 0 1 = 1 := by
  have e1 : {u | p4 u 0 ∧ ¬ p4 u 1} = ∅ := by
    ext u; fin_cases u <;> simp [p4]
  have e2 : {u | p4 u 1 ∧ ¬ p4 u 0} = {1} := by
    ext u; fin_cases u <;> simp [p4]
  simp [distinctnessRight, e1, e2]

theorem distinctnessLeft_k22 : distinctnessLeft k22 0 1 = 0 := by
  simp [distinctnessLeft, k22]

theorem distinctness_p4 : distinctness p4 = 1 := by
  apply le_antisymm ((distinctness_le_left (show (0 : Fin 2) ≠ 1 by decide)).trans
    distinctnessLeft_p4.le)
  apply le_csInf ⟨1, Or.inl ⟨0, 1, by decide, distinctnessLeft_p4⟩⟩
  rintro d (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
  · fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact distinctnessLeft_p4.ge
    · have h := distinctnessLeft_p4
      unfold distinctnessLeft at h ⊢
      rw [max_comm]; exact h.ge
    · exact absurd rfl hab
  · fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact distinctnessRight_p4.ge
    · have h := distinctnessRight_p4
      unfold distinctnessRight at h ⊢
      rw [max_comm]; exact h.ge
    · exact absurd rfl hab

theorem distinctness_k22 : distinctness k22 = 0 :=
  Nat.le_zero.mp ((distinctness_le_left (show (0 : Fin 2) ≠ 1 by decide)).trans
    distinctnessLeft_k22.le)

example : IsMatching diag := by unfold IsMatching; decide
example : ¬ IsMatching p4 := fun h => absurd (h.1 0 0 1 (by decide) (by decide)) (by decide)

example : distinctness p4 + 1 ≤ bipReadability p4 :=
  distinctness_add_one_le_bipReadability p4 fun h =>
    absurd (h.1 0 0 1 (by decide) (by decide)) (by decide)

/-! ### Hadamard graphs -/

/-- The vertex `(1, 0)` of `H₂`. -/
def e10 : HadamardVertex 2 := ⟨fun i => if i = 0 then 1 else 0, by decide⟩

/-- The vertex `(0, 1)` of `H₂`. -/
def e01 : HadamardVertex 2 := ⟨fun i => if i = 0 then 0 else 1, by decide⟩

/-- The vertex `(1, 1)` of `H₂`. -/
def e11 : HadamardVertex 2 := ⟨fun _ => 1, by decide⟩

example : hadamardGraph 2 e10 e10 := by
  simp [hadamardGraph, e10, dotProduct]

example : hadamardGraph 2 e10 e11 := by
  simp [hadamardGraph, e10, e11, dotProduct]

example : ¬ hadamardGraph 2 e10 e01 := by
  simp [hadamardGraph, e10, e01, dotProduct, Fin.sum_univ_two]

example : ¬ hadamardGraph 2 e11 e11 := by
  simp only [hadamardGraph, e11, dotProduct, Fin.sum_univ_two, mul_one]; decide

example : Nat.card (HadamardVertex 2) = 3 := by rw [card_hadamardVertex]; norm_num

example : distinctness (hadamardGraph 2) = 1 := distinctness_hadamardGraph le_rfl

example : 2 ≤ bipReadability (hadamardGraph 2) :=
  two_pow_sub_two_add_one_le_bipReadability_hadamardGraph le_rfl

/-- In `H₃`, the vertices `e₀` and `e₁` have exactly two common neighbours. -/
example : {v | hadamardGraph 3 ⟨Pi.single 0 1, by decide⟩ v ∧
    hadamardGraph 3 ⟨Pi.single 1 1, by decide⟩ v}.ncard = 2 :=
  (ncard_commonNeighbours_hadamardGraph (by norm_num) (by decide)).1

end MathlibExtTest.Combinatorics.Digraph.ReadabilityBounds
