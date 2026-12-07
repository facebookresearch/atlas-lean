/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram

/-! # Finite-sample histogram tests -/

open MeasureTheory ProbabilityTheory Finset

-- A one-draw experiment lives on the original finite state space, not a sequence space.
-- The observed histogram is one-hot even for measures with zero-probability cells.
example (ν : Measure Bool) [IsProbabilityMeasure ν] :
    HasLaw (fun b c : Bool => if b = c then 1 else 0 : Bool → Bool → ℕ)
      (multinomial 1 (fun c => ν.real {c}) (fun _ => measureReal_nonneg)
        (by rw [sum_measureReal_singleton, coe_univ, probReal_univ])).toMeasure ν := by
  have h := iIndepFun.hasLaw_fin_histogram (n := 1) (X := fun _ => id)
    (fun _ => (MeasurePreserving.id ν).hasLaw) iIndepFun.of_subsingleton
  convert h using 1
  funext b c
  by_cases he : b = c <;> simp [he]

-- With no draws on the one-point probability space, both Boolean cell counts are zero.
example (ν : Measure Bool) [IsProbabilityMeasure ν] :
    HasLaw (fun _ : Unit => (0 : Bool → ℕ))
      (multinomial 0 (fun c => ν.real {c}) (fun _ => measureReal_nonneg)
        (by rw [sum_measureReal_singleton, coe_univ, probReal_univ])).toMeasure
        (Measure.dirac ()) := by
  have h := iIndepFun.hasLaw_fin_histogram (n := 0) (X := fun i => Fin.elim0 i)
    (μ := Measure.dirac ()) (ν := ν) (fun i => Fin.elim0 i) iIndepFun.of_subsingleton
  convert h using 1
  funext ω c
  simp
