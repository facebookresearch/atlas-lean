/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesExpansion

/-!
# Expanding the dominating series of `J(U*)`: API checks
-/

@[expose] public section

open MetaMathlibExt
open scoped LSeries.notation

/-- For `R = {x² + y²}` the first coefficients count `a(q) = 1`. -/
example : reducedFormsFirstCoeffs {(1, 0, 1)} 1 = 1 := by
  simp only [reducedFormsFirstCoeffs, Finset.sum_singleton]
  norm_num

/-- For `R = {x² + y²}` the dominating series is absolutely summable at `s = 2`. -/
example : LSeriesSummable (fun n => (((zetaTwoSqCoeffs ⍟ fun m => (reducedFormsCoeffs {(1, 0, 1)} ⍟
        reducedFormsCoeffs {(1, 0, 1)}) m - if (m : ℝ) < 5 then (reducedFormsFirstCoeffs {(1, 0, 1)} ⍟
          reducedFormsFirstCoeffs {(1, 0, 1)}) m else 0) n : ℝ) : ℂ)) 2 :=
  (LSeries_oesterleDominatingSeries_eq {(1, 0, 1)} (by simp) 5 (by norm_num)).2.2.1

#check @LSeries_oesterleDominatingSeries_eq
