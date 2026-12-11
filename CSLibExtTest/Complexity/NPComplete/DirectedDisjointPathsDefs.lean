/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedDisjointPathsDefs

namespace MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedDisjointPathsInstance) :
    directedDisjointPathsDec (bitEncode i) = true ↔
      WellFormed i ∧ DirectedDisjointPathsFeasible i := by
  simp [directedDisjointPathsDec, bitDecode_bitEncode]

/-- `DAdj` reads the arc list in its direction. -/
example : DAdj [(0, 1)] 0 1 = true ∧ DAdj [(0, 1)] 1 0 = false := by decide

/-- An entry read at a valid position belongs to the list. -/
private theorem getD_mem (l : List ℕ) (j : ℕ) (h : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem _

/-- The arc `0 → 1` carries the one pair `(0, 1)`. -/
private theorem arc_feasible (A : List (ℕ × ℕ)) (hA : (0, 1) ∈ A) :
    DirectedDisjointPathsFeasible (2, A, [(0, 1)]) := by
  refine ⟨[[0, 1]], rfl, fun p hp => ?_,
    fun p hp q hq hpq => absurd (by simp at hp hq; omega) hpq⟩
  obtain rfl : p = 0 := by simpa using hp
  refine ⟨by decide, by decide, rfl, rfl, by dsimp only; decide, fun j hj => ?_⟩
  obtain rfl : j = 0 := by simp at hj; omega
  simpa [DAdj] using hA

/-- The decision problem accepts the pair `(0, 1)` along the arc `0 → 1`. -/
example : directedDisjointPathsDec
    (bitEncode ((2, [(0, 1)], [(0, 1)]) : DirectedDisjointPathsInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], [(0, 1)]) : DirectedDisjointPathsInstance) := by
    unfold WellFormed; decide
  simp [directedDisjointPathsDec, bitDecode_bitEncode, hw, arc_feasible [(0, 1)] (by simp)]

/-- Arcs are directed: no path runs from `1` to `0` along `0 → 1`. -/
private theorem reverse_infeasible :
    ¬ DirectedDisjointPathsFeasible (2, [(0, 1)], [(1, 0)]) := by
  rintro ⟨paths, -, hp, -⟩
  obtain ⟨-, hlen, hs, ht, -, hstep⟩ := hp 0 (by decide)
  generalize paths.getD 0 [] = l at hlen hs ht hstep
  change l.getD 0 0 = 1 at hs
  change l.getD (l.length - 1) 0 = 0 at ht
  by_cases h1 : l.length = 1
  · rw [h1, Nat.sub_self] at ht
    exact absurd (hs.symm.trans ht) (by decide)
  · have := hstep 0 (by omega)
    rw [hs] at this
    change DAdj [(0, 1)] 1 _ = true at this
    simp [DAdj] at this

/-- It rejects the well-formed pair `(1, 0)`. -/
example : WellFormed ((2, [(0, 1)], [(1, 0)]) : DirectedDisjointPathsInstance) ∧
    directedDisjointPathsDec
      (bitEncode ((2, [(0, 1)], [(1, 0)]) : DirectedDisjointPathsInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [directedDisjointPathsDec, bitDecode_bitEncode, reverse_infeasible]⟩

/-- Paths of different pairs share no vertex: the pairs `(0, 1)` and `(1, 2)` both need
vertex `1`. -/
example : ¬ DirectedDisjointPathsFeasible (3, [(0, 1), (1, 2)], [(0, 1), (1, 2)]) := by
  rintro ⟨paths, -, hp, hdisj⟩
  obtain ⟨-, hlen0, -, ht0, -, -⟩ := hp 0 (by decide)
  obtain ⟨-, hlen1, hs1, -, -, -⟩ := hp 1 (by decide)
  change (paths.getD 0 []).getD ((paths.getD 0 []).length - 1) 0 = 1 at ht0
  change (paths.getD 1 []).getD 0 0 = 1 at hs1
  have m0 := getD_mem _ _ (show (paths.getD 0 []).length - 1 < (paths.getD 0 []).length by
    omega)
  have m1 := getD_mem _ _ (show 0 < (paths.getD 1 []).length by omega)
  rw [ht0] at m0
  rw [hs1] at m1
  exact hdisj 0 (by decide) 1 (by decide) (by decide) 1 (by decide) m0 m1

/-- Malformed but feasible: the arc listed twice still carries the pair; the decision problem
rejects the instance only through `WellFormed`. -/
example : DirectedDisjointPathsFeasible (2, [(0, 1), (0, 1)], [(0, 1)]) ∧
    directedDisjointPathsDec
      (bitEncode ((2, [(0, 1), (0, 1)], [(0, 1)]) : DirectedDisjointPathsInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (0, 1)], [(0, 1)]) : DirectedDisjointPathsInstance) :=
    fun h => absurd h.1 (by decide)
  exact ⟨arc_feasible _ (by simp), by simp [directedDisjointPathsDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedDisjointPathsDec [true] = false := by
  have h : bitDecode (α := DirectedDisjointPathsInstance) [true] = none := rfl
  simp [directedDisjointPathsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths
