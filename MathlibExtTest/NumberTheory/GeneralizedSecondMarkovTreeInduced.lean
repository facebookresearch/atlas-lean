/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

open MetaMathlibExt

private theorem rootTriple : IsGenMarkovTriple 0 1 2 1 :=
  isGenMarkovTriple_iff.mpr (by decide)

-- Independently check the equation 9 + 36 + 9 = 3 * 6 * 3 and the three divisibilities.
private theorem rootInduced : IsInducedGenSecondMarkovSolution 0 3 6 3 :=
  isInducedGenSecondMarkovSolution_iff.mpr (by decide)

example : IsInducedGenSecondMarkovSolution 0
    (3 * ((genMarkovTree 0 []).1 : ℤ)) (3 * ((genMarkovTree 0 []).2.1 : ℤ))
    (3 * ((genMarkovTree 0 []).2.2 : ℤ)) := by
  rw [genMarkovTree_nil]
  simpa using rootInduced

-- The three scaled coordinates recover (1, 2, 1), whose unique path is the empty path.
example : ∃! w, (3 * ((genMarkovTree 0 w).1 : ℤ), 3 * ((genMarkovTree 0 w).2.1 : ℤ),
    3 * ((genMarkovTree 0 w).2.2 : ℤ)) = ((3 : ℤ), 6, 3) := by
  have hnil : (3 * ((genMarkovTree 0 []).1 : ℤ), 3 * ((genMarkovTree 0 []).2.1 : ℤ),
      3 * ((genMarkovTree 0 []).2.2 : ℤ)) = ((3 : ℤ), 6, 3) := by
    rw [genMarkovTree_nil]
    norm_num
  refine ⟨[], hnil, ?_⟩
  intro w h
  have htree : genMarkovTree 0 w = (1, 2, 1) := by
    have ha := congrArg Prod.fst h
    have hb := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h
    have hc := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h
    dsimp at ha hb hc
    have ha' : (genMarkovTree 0 w).1 = 1 := by omega
    have hb' : (genMarkovTree 0 w).2.1 = 2 := by omega
    have hc' : (genMarkovTree 0 w).2.2 = 1 := by omega
    exact Prod.ext ha' (Prod.ext hb' hc')
  obtain ⟨v, _, hv⟩ := (genMarkovTree_isGenMarkovTriple_and_once 0).2
    1 2 1 rootTriple (by decide) (by decide)
  exact (hv w htree).trans (hv [] (genMarkovTree_nil 0)).symm

example : ∃! w, (3 * ((genMarkovTree 0 w).1 : ℤ), 3 * ((genMarkovTree 0 w).2.1 : ℤ),
    3 * ((genMarkovTree 0 w).2.2 : ℤ)) = ((3 : ℤ), 6, 3) := by
  simpa only [Nat.cast_zero, mul_zero, add_zero, sub_zero] using
    (genSecondMarkovTree_induced_and_once 0).2 3 6 3 rootInduced (by decide) (by decide)
