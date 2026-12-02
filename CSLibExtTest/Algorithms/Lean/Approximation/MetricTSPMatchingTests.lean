/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MetricTSPMatching
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Fintype.Basic

/-!
# Tests for the matching bound behind Christofides' heuristic

Four points `0, 1, 2, 3` on a line, at unit spacing, with the distance along the line as the cost.
The closed walk `0, 1, 2, 3` costs `6`. The examples compute walk costs (with and without repeated
vertices), build a perfect matching on the four points by hand and compute its weight, show that
a minimum-weight perfect matching exists and satisfies the bound, that the bound can fail for a
perfect matching that is not of minimum weight, that the bound is attained on a two-point set,
and that the empty set has only matchings of weight `0`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MetricTSP

open MathlibExt.Combinatorics.Matching.GaleShapley (PerfectMatching)

/-- The distance between points `i` and `j` of a line with unit spacing. -/
private def lineCost (i j : Fin 4) : ℕ := ((i : ℕ) - j) + ((j : ℕ) - i)

private theorem lineCost_symm : ∀ x y, lineCost x y = lineCost y x := by decide

private theorem lineCost_triangle : ∀ x y z, lineCost x z ≤ lineCost x y + lineCost y z := by
  decide

private theorem walk_visits : ∀ v : Fin 4, v ∈ [0, 1, 2, 3] := by decide

/-! ### Walk costs -/

example : tourCost lineCost [0, 1, 2, 3] = 6 := by decide

-- A closed walk may repeat vertices: `0, 2, 0, 1, 3` costs `2 + 2 + 1 + 2 + 3`.
example : tourCost lineCost [0, 2, 0, 1, 3] = 10 := by decide

/-! ### A perfect matching built by hand -/

/-- The pairing `0 ↦ 3`, `1 ↦ 2` of the first entries `{0, 1}` with the other two points. -/
private def farPairing :
    PerfectMatching ↥({0, 1} : Finset (Fin 4)) ↥((Finset.univ : Finset (Fin 4)) \ {0, 1}) where
  toFun a := ⟨3 - a.1, by obtain ⟨a, ha⟩ := a; revert a; decide⟩
  invFun b := ⟨3 - b.1, by obtain ⟨b, hb⟩ := b; revert b; decide⟩
  left_inv a := by obtain ⟨a, ha⟩ := a; revert a; decide
  right_inv b := by obtain ⟨b, hb⟩ := b; revert b; decide

/-- The perfect matching `{0, 3}`, `{1, 2}` on the four points. -/
private def far : PerfectMatchingOn (Finset.univ : Finset (Fin 4)) :=
  ⟨{0, 1}, Finset.subset_univ _, farPairing⟩

example : far.weight lineCost = 4 := by decide

-- The bound fails for this perfect matching, which is not of minimum weight: `2 • 4 > 6`.
example : ¬ 2 • far.weight lineCost ≤ tourCost lineCost [0, 1, 2, 3] := by decide

/-! ### The bound -/

-- Every minimum-weight perfect matching on the four points costs at most `3`.
example (M : PerfectMatchingOn (Finset.univ : Finset (Fin 4)))
    (hM : ∀ M' : PerfectMatchingOn (Finset.univ : Finset (Fin 4)),
      M.weight lineCost ≤ M'.weight lineCost) :
    2 • M.weight lineCost ≤ 6 := by
  have h := two_nsmul_weight_le_tourCost lineCost_symm lineCost_triangle walk_visits
    (by decide) M hM
  rwa [show tourCost lineCost [0, 1, 2, 3] = 6 by decide] at h

-- The hypotheses can be met: a minimum-weight perfect matching exists.
example : ∃ M : PerfectMatchingOn (Finset.univ : Finset (Fin 4)),
    2 • M.weight lineCost ≤ tourCost lineCost [0, 1, 2, 3] := by
  obtain ⟨M, hM⟩ := PerfectMatchingOn.exists_forall_weight_le lineCost
    (O := (Finset.univ : Finset (Fin 4))) (by decide)
  exact ⟨M, two_nsmul_weight_le_tourCost lineCost_symm lineCost_triangle walk_visits
    (by decide) M hM⟩

-- A walk that repeats vertices.
example (M : PerfectMatchingOn (Finset.univ : Finset (Fin 4)))
    (hM : ∀ M' : PerfectMatchingOn (Finset.univ : Finset (Fin 4)),
      M.weight lineCost ≤ M'.weight lineCost) :
    2 • M.weight lineCost ≤ tourCost lineCost [0, 2, 0, 1, 3] :=
  two_nsmul_weight_le_tourCost lineCost_symm lineCost_triangle (by decide) (by decide) M hM

/-! ### Two points: the bound is attained -/

/-- The pairing `0 ↦ 3` of the first entry `0` with the other point of `{0, 3}`. -/
private def endsPairing :
    PerfectMatching ↥({0} : Finset (Fin 4)) ↥(({0, 3} : Finset (Fin 4)) \ {0}) where
  toFun _ := ⟨3, by decide⟩
  invFun _ := ⟨0, by decide⟩
  left_inv a := by obtain ⟨a, ha⟩ := a; revert a; decide
  right_inv b := by obtain ⟨b, hb⟩ := b; revert b; decide

/-- The perfect matching `{0, 3}` on the two end points. -/
private def ends : PerfectMatchingOn ({0, 3} : Finset (Fin 4)) :=
  ⟨{0}, by decide, endsPairing⟩

-- Its weight is `3`, and twice that is the cost `6` of the walk `0, 1, 2, 3`.
example : 2 • ends.weight lineCost = tourCost lineCost [0, 1, 2, 3] := by decide

-- The bound for a walk that visits only the elements of the set.
example (M : PerfectMatchingOn ({0, 3} : Finset (Fin 4)))
    (hM : ∀ M' : PerfectMatchingOn ({0, 3} : Finset (Fin 4)),
      M.weight lineCost ≤ M'.weight lineCost) :
    2 • M.weight lineCost ≤ tourCost lineCost [3, 0] :=
  two_nsmul_weight_le_tourCost_of_subset lineCost_symm lineCost_triangle (by decide) (by decide)
    M hM

/-! ### The empty set -/

example (M : PerfectMatchingOn (∅ : Finset (Fin 4))) : M.weight lineCost = 0 := by
  have : IsEmpty M.firsts := ⟨fun a => by simpa using M.firsts_subset a.2⟩
  simp [PerfectMatchingOn.weight]

example : Nonempty (PerfectMatchingOn (∅ : Finset (Fin 4))) :=
  PerfectMatchingOn.nonempty_of_even (by decide)

end Cslib.Algorithms.Lean.MetricTSP
