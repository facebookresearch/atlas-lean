/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.AlleeExtinctionThreshold
import Mathlib.Tactic.NormNum

/-! Tests for the generalized Allee model at its three equilibria and for two shape parameters. -/

open Domains.Biology.CancerGenomics.AlleeExtinctionThreshold

namespace DomainsTest.Biology.CancerGenomics.AlleeExtinctionThreshold

example : alleeRhs 1 1 1 4 0 = 0 ∧ alleeRhs 1 1 1 4 1 = 0 ∧ alleeRhs 1 1 1 4 4 = 0 := by
  norm_num [alleeRhs, Real.rpow_one]

example :
    HasDerivAt (alleeRhs 1 1 1 4) (3 / 4) 1 ∧ HasDerivAt (alleeRhs 1 1 1 4) (-3) 4 ∧
      |deriv (alleeRhs 1 1 1 4) 1 / deriv (alleeRhs 1 1 1 4) 4| = 1 / 4 := by
  obtain ⟨_, _, _, hA, hK, _, _, hratio, _⟩ :=
    alleeRhs_linearization (ν := 1) (r := 1) (A := 1) (K := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Real.rpow_one] at hA ⊢
    exact hA
  · norm_num [Real.rpow_one] at hK ⊢
    exact hK
  · rw [hA.deriv, hK.deriv, hratio]
    norm_num [Real.rpow_one]

example : |deriv (alleeRhs 2 3 1 4) 1 / deriv (alleeRhs 2 3 1 4) 4| = 1 / 2 := by
  obtain ⟨_, _, _, hA, hK, _, _, hratio, _⟩ :=
    alleeRhs_linearization (ν := 2) (r := 3) (A := 1) (K := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hA.deriv, hK.deriv, hratio, ← Real.sqrt_eq_rpow,
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end DomainsTest.Biology.CancerGenomics.AlleeExtinctionThreshold
