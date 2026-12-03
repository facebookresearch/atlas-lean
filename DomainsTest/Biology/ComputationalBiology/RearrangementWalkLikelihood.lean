/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.RearrangementWalkLikelihood

/-!
# Tests for the maximum likelihood rearrangement distance on a rearrangement group
-/

namespace DomainsTest.Biology.ComputationalBiology.RearrangementWalkLikelihoodTest

open Equiv Domains.Biology.ComputationalBiology.RearrangementWalkLikelihood
open scoped NNReal

/-! The adjacent-pair inversions of a circular genome: nine for nine regions, `(12)`, `(23)` and
`(31)` for three, and the single transposition for two regions. -/

example : (circularSwaps 9).card = 9 := by decide
example : swap (8 : ZMod 9) 0 ∈ circularSwaps 9 := by decide
example : swap (1 : ZMod 9) 3 ∉ circularSwaps 9 := by decide
example : circularSwaps 3 = {swap 1 2, swap 2 3, swap 3 1} := by decide
example : (circularSwaps 2).card = 1 := by decide

/-! Rotations and reflections are in the dihedral group of the circle and normalise the
adjacent-pair inversions; a transposition of two adjacent positions is not in it for nine
regions. -/

example : Equiv.addRight (1 : ZMod 9) ∈ dihedralSubgroup 9 := ⟨.r 1, rfl⟩
example : dihedralPerm 9 (.sr 0) 2 = -2 := rfl
example : dihedralPerm 9 (.sr 0) * swap 1 2 * (dihedralPerm 9 (.sr 0))⁻¹ ∈ circularSwaps 9 :=
  (dihedralSubgroup_le_normalizer 9 ⟨.sr 0, rfl⟩ (swap 1 2)).1 (by decide)

/-! Walk counts: one empty walk to the identity and none elsewhere; each generator is reached by
one walk of length one; with three regions, `α_2(e) = 3` (a generator and back) and the
transpositions are reached by no walk of even length. -/

example : walkCount (circularSwaps 9) 0 (1 : Perm (ZMod 9)) = 1 := by
  rw [walkCount_zero]
  rfl

example : walkCount (circularSwaps 9) 0 (swap 1 2) = 0 := by
  rw [walkCount_zero]
  decide

example : walkCount (circularSwaps 9) 1 (swap 1 2) = 1 := by
  rw [walkCount_succ]
  simp only [walkCount_zero]
  decide

example : walkCount (circularSwaps 3) 2 (1 : Perm (ZMod 3)) = 3 := by
  simp only [walkCount_succ, walkCount_zero]
  decide

example : walkCount (circularSwaps 3) 2 (swap 1 2) = 0 := by
  simp only [walkCount_succ, walkCount_zero]
  decide

/-! At `μ = 0` no event occurs: the likelihood is `1` at the identity and `0` elsewhere. -/

example (g : Perm (ZMod 9)) :
    likelihood (circularSwaps 9) g 0 = if g = 1 then 1 else 0 := by
  rw [← (hasSum_likelihood (circularSwaps 9) g 0).tsum_eq, tsum_eq_single 0]
  · simp [walkCount_zero]
  · intro i hi
    simp [hi]

/-! Minimal distances: `0` for the identity and `1` for a generator. -/

example : minDistance (circularSwaps 9) (1 : Perm (ZMod 9)) = 0 :=
  minDistance_eq (by rw [walkCount_zero]; decide) fun i hi => absurd hi (Nat.not_lt_zero i)

example : minDistance (circularSwaps 9) (swap 1 2) = 1 := by
  refine minDistance_eq ?_ fun i hi => ?_
  · rw [walkCount_succ]
    simp only [walkCount_zero]
    decide
  · rw [Nat.lt_one_iff.1 hi, walkCount_zero]
    decide

end DomainsTest.Biology.ComputationalBiology.RearrangementWalkLikelihoodTest
