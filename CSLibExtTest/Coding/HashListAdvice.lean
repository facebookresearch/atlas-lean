/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.HashListAdvice
import Mathlib.Tactic.NormNum

/-! # Three qualifying inputs for a single response state -/

namespace Cslib.CodingTheory.HashListAdviceTests

open Cslib.Crypto.BoundedUniversalHashing Cslib.CodingTheory.HashListAdvice Finset Real

-- For key j the response is j, while each hash word is constant. All three inputs therefore
-- agree with this one state on exactly 1/3 of keys, below the unique-recovery cutoff 1/2.
private def H (_ x : Fin 3) := x
private def A (_ : Unit) (j : Fin 3) := j

private theorem universal {ε : ℝ} (hε : 0 ≤ ε) : IsBoundedUniversal H ε := by
  refine ⟨inferInstance, hε, fun x y hxy ↦ ?_⟩
  simpa [collisionProbability, H, hxy] using hε

private theorem oneMatch (x : Fin 3) {d : DecidablePred (fun j ↦ A () j = H j x)} :
    (@Finset.filter _ (fun j ↦ A () j = H j x) d univ).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨x, ?_⟩
  ext j
  rw [mem_filter, mem_singleton]
  exact and_iff_right (mem_univ j)

example : agreementList H A 0 () = univ := by
  classical
  ext x
  simp only [agreementList, mem_filter, mem_univ, true_and, oneMatch, Fintype.card_fin]
  norm_num

-- For a fixed decoder each of the three different inputs is recoverable with some advice.
example (x : Fin 3) : ∃ a : Fin 9, adviceDecode H A 0 () a = some x := by
  apply exists_advice_of_agreement (universal (ε := 0) le_rfl)
  rw [oneMatch, Fintype.card_fin]
  norm_num

-- The very same family also satisfies the weaker collision bound ε=1/9, but now all three
-- inputs sit exactly on the square-root cutoff, so the strict list is empty.
example : IsBoundedUniversal H (1 / 9) ∧ agreementList H A (1 / 9) () = ∅ := by
  refine ⟨universal (by norm_num), ?_⟩
  classical
  have hroot : √(1 / 9 : ℝ) = 1 / 3 := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  unfold agreementList
  apply filter_eq_empty_iff.mpr
  intro x _
  rw [hroot, oneMatch, Fintype.card_fin]
  norm_num

end Cslib.CodingTheory.HashListAdviceTests
