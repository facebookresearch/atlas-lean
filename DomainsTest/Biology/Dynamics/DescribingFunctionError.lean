/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DescribingFunctionError

/-!
# Tests for the describing-function error bound

At frequency `2`, combine the first- and second-harmonic error bounds for a
`π`-periodic real signal whose total variation on `[-π/2, π/2]` is at most `V`.

Sources: C. R. Giardina and P. M. Chirlian, "Bounds on the truncation error of periodic
signals", IEEE Transactions on Circuit Theory 19(2) (1972), 206–207; A. Dey
and S. Sen, "Describing function-based approximations of biomolecular systems", IET Systems
Biology 12(3) (2018), https://doi.org/10.1049/iet-syb.2017.0026, PMCID PMC8687285, Section 3,
Definition 1 and Theorem 1.
-/

@[expose] public section

namespace DomainsTest.Biology.Dynamics.DescribingFunctionError

open WantedExt.Biology.DescribingFunctionErrorWanted
open scoped ENNReal NNReal

example (f : ℝ → ℝ) (V : ℝ≥0) (hper : Function.Periodic f Real.pi)
    (hV : eVariationOn f (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ≤ (V : ℝ≥0∞)) :
    meanSquareError f 2 (by norm_num) 1 + meanSquareError f 2 (by norm_num) 2 ≤
      3 * (V : ℝ) ^ 2 / (4 * Real.pi) := by
  have h := fourierTail_error_bound f 2 V (by norm_num) (by simpa using hper) hV
  have htwo := h.1 2 (by norm_num)
  calc
    _ ≤ (V : ℝ) ^ 2 / (Real.pi * 2) + (V : ℝ) ^ 2 / (Real.pi * 2 * (2 : ℕ)) :=
      add_le_add h.2 htwo
    _ = _ := by norm_num; field_simp; ring

end DomainsTest.Biology.Dynamics.DescribingFunctionError
