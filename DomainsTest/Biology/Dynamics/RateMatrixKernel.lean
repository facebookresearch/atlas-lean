/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.RateMatrixKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the kernel of an irreducible rate matrix
-/

namespace DomainsTest.Biology.Dynamics.RateMatrixKernel

open Domains.Biology.Dynamics.RateMatrixKernel
open MathlibExt.Biology.Dynamics.SystemsBiology Matrix

private def twoStateRate : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

private theorem twoStateRate_isRateMatrix : ProbabilityTheory.IsRateMatrix twoStateRate := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [twoStateRate]
  · intro i
    fin_cases i <;> norm_num [twoStateRate, Fin.sum_univ_two]

private theorem twoStateRate_irreducible : IsIrreducible twoStateRate := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact .single ⟨by decide, by norm_num [twoStateRate]⟩
  · exact .single ⟨by decide, by norm_num [twoStateRate]⟩
  · exact .refl

/-- The two-state maximum principle forces the two coordinates to agree. -/
example (d : Fin 2 → ℝ) (hd : twoStateRate *ᵥ d = 0) : d 0 = d 1 := by
  obtain ⟨c, hc⟩ :=
    eq_const_of_mulVec_eq_zero twoStateRate_isRateMatrix twoStateRate_irreducible hd
  rw [hc 0, hc 1]

end DomainsTest.Biology.Dynamics.RateMatrixKernel
