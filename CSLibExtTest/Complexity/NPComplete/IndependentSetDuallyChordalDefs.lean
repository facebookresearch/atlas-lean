/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetDuallyChordalDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TriangleFreeIndependentSetInstance) :
    independentSetDuallyChordalDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [independentSetDuallyChordalDec, bitDecode_bitEncode]

private theorem adj_iff (i : TriangleFreeIndependentSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : TriangleFreeIndependentSetInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- A finset with no two adjacent members is independent. -/
private theorem indep_of (i : TriangleFreeIndependentSetInstance) (s : Finset (Fin i.1))
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ (Graph i).Adj u v) :
    (Graph i).IsIndepSet (s : Set (Fin i.1)) :=
  fun u hu v hv huv => h u hu v hv huv


/-- The path `0 - 1 - 2 - 3` with bound `K = 2`. -/
private abbrev p4 : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 2)

/-- The same path with bound `K = 3`. -/
private abbrev p4Three : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 3)

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` with bound `K = 2`. -/
private abbrev c4 : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2)

/-- The vertices `0` and `2` are independent. -/
private theorem p4_feasible : TriangleFreeIndependentSetFeasible p4 :=
  ⟨{0, 2}, by decide, indep_of _ _ (by decide)⟩

/-- Any three vertices of the path include two consecutive ones. -/
private theorem p4Three_infeasible : ¬ TriangleFreeIndependentSetFeasible p4Three := by
  rintro ⟨s, hs, hind⟩
  have h : ∀ s : Finset (Fin 4), 3 ≤ s.card → ∃ u ∈ s, ∃ w ∈ s, (Graph p4Three).Adj u w := by
    decide
  obtain ⟨u, hu, w, hw, huw⟩ := h s hs
  exact hind hu hw huw.ne huw

/-- Opposite vertices `0` and `2` of the 4-cycle are independent. -/
private theorem c4_feasible : TriangleFreeIndependentSetFeasible c4 :=
  ⟨{0, 2}, by decide, indep_of _ _ (by decide)⟩

/-- The order `0, 1, 2, 3` along the path is a maximum neighbourhood ordering: at each position
the next vertex (or the last one) is a maximum neighbour. -/
private theorem p4_ordering : IsMaximumNeighbourhoodOrdering (Graph p4) (Equiv.refl _) := by
  unfold IsMaximumNeighbourhoodOrdering
  decide

/-- The 4-cycle is not dually chordal: whatever vertex comes first, its closed neighbourhood
reaches all four vertices in two steps, and no closed neighbourhood holds all four. -/
private theorem c4_not_duallyChordal : ¬ DuallyChordal (Graph c4) := by
  rintro ⟨σ, h⟩
  obtain ⟨j, -, hj, hk⟩ := h 0
  have key : ∀ a b : Fin 4, (b = a ∨ (Graph c4).Adj a b) →
      ∃ x, (x = a ∨ (Graph c4).Adj a x) ∧ ∃ y, (y = x ∨ (Graph c4).Adj x y) ∧
        ¬ (y = b ∨ (Graph c4).Adj b y) := by decide
  obtain ⟨x, hx, y, hy, hb⟩ := key (σ 0) (σ j) (hj.imp (congrArg σ) id)
  apply hb
  have hx' : σ.symm x = 0 ∨ (Graph c4).Adj (σ 0) (σ (σ.symm x)) := by
    rcases hx with rfl | hx
    · exact Or.inl (σ.symm_apply_apply 0)
    · exact Or.inr (by simpa using hx)
  have hy' : σ.symm y = σ.symm x ∨ (Graph c4).Adj (σ (σ.symm x)) (σ (σ.symm y)) := by
    rcases hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (by simpa using hy)
  rcases hk (σ.symm x) (Fin.zero_le _) hx' (σ.symm y) (Fin.zero_le _) hy' with h | h
  · exact Or.inl (by rw [← h]; simp)
  · exact Or.inr (by simpa using h)

/-- The decision problem accepts the path with `K = 2`. -/
example : independentSetDuallyChordalDec (bitEncode p4) = true := by
  have hw : WellFormed p4 := ⟨by decide, ⟨_, p4_ordering⟩, by decide, by decide⟩
  simp [independentSetDuallyChordalDec, bitDecode_bitEncode, hw, p4_feasible]

/-- The path with `K = 3` is dually chordal but has no independent set of size `3`: rejected. -/
example : independentSetDuallyChordalDec (bitEncode p4Three) = false := by
  have hw : WellFormed p4Three := ⟨by decide, ⟨_, p4_ordering⟩, by decide, by decide⟩
  simp [independentSetDuallyChordalDec, bitDecode_bitEncode, hw, p4Three_infeasible]

/-- The 4-cycle has the independent set `{0, 2}`, but it is not dually chordal: rejected. -/
example : TriangleFreeIndependentSetFeasible c4 ∧
    independentSetDuallyChordalDec (bitEncode c4) = false := by
  have hw : ¬ WellFormed c4 := fun h => c4_not_duallyChordal h.2.1
  exact ⟨c4_feasible, by simp [independentSetDuallyChordalDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : independentSetDuallyChordalDec [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [independentSetDuallyChordalDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal
