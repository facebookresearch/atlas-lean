/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SamplingFraction
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Checks on sampling-fraction correction and available-case normalization -/

open Domains.Biology.Omics.SamplingFraction Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.AvailableCases

set_option linter.privateModule false

-- Precisions 1 and 1/3 give weights 3/4 and 1/4. Even after removing a row
-- offset of 8 the first estimated residual is 1, not its oracle value 4.
example : estimatedResidual ({false, true} : Finset Bool) (fun j ↦ if j then 3 else 1)
    (fun j ↦ 8 + if j then 0 else 4) false = 1 := by
  norm_num [estimatedResidual, precisionWeight]

-- Only the sample offset varies: samples 1, 2 and 3 have offsets -4, -2 and 0. At sample 1
-- both features are present. Their different centering panels have means -3 and -2, so even
-- with equal weights the row correction cannot remove both centered offsets.
example :
    let offset : ℕ → ℝ := fun i ↦ if i = 1 then -4 else if i = 2 then -2 else 0
    let panel : Bool → Finset ℕ := fun j ↦ if j then {1, 3} else {1, 2}
    let row : Bool → ℝ := fun j ↦ centered (panel j) offset 1
    let residual := estimatedResidual ({false, true} : Finset Bool) (fun _ ↦ 1) row
    row false = -1 ∧ row true = -2 ∧ residual false = 1 / 2 ∧ residual true = -1 / 2 := by
  norm_num [centered, expect_eq_sum_div_card, estimatedResidual, precisionWeight]

-- An unconditional witness with positive signal *and* noise variances. For each of two
-- samples both features see the same standard Gaussian signal, plus independent unit-variance
-- errors for the two features. Distinct samples use disjoint coordinates of the product law.
private abbrev Coord := Fin 2 × Option Bool
private abbrev NoiseSpace := Coord → ℝ
private noncomputable abbrev law (_ : Coord) : Measure ℝ := gaussianReal 0 1
private noncomputable abbrev modelLaw : Measure NoiseSpace := Measure.pi law
private def coord (a : Coord) (ω : NoiseSpace) : ℝ := ω a

private theorem coord_mem (a : Coord) : MemLp (coord a) 2 modelLaw :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval law a)

private theorem coord_cov (a b : Coord) :
    cov[coord a, coord b; modelLaw] = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp only [↓reduceIte, covariance_self (coord_mem a).aemeasurable]
    change Var[fun ω ↦ id (Function.eval a ω); modelLaw] = 1
    rw [(measurePreserving_eval law a).variance_fun_comp (f := id) aemeasurable_id]
    simp [law, variance_id_gaussianReal]
  · have hi : iIndepFun coord modelLaw :=
      iIndepFun_pi (μ := law) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    simpa [h] using (hi.indepFun h).covariance_eq_zero (coord_mem a) (coord_mem b)

private def signal (i : Fin 2) (_ : Bool) := coord (i, none)
private def error (i : Fin 2) (j : Bool) := coord (i, some j)

private theorem concreteMoments : LogMoments signal error (fun _ _ ↦ 1) 1 modelLaw where
  signalL2 i _ := coord_mem _
  errorL2 i j := coord_mem _
  signalCov i k l m := by simp [signal, coord_cov]
  errorCov i k l m := by simp [error, coord_cov]
  mixedCov i k l m := by simp [signal, error, coord_cov]

-- Two unit latent variances, unit error variances and latent correlation +1 give +1/2
-- after oracle correction. This assertion is about the actual random residuals, not a
-- scalar substitution on an assumed covariance formula.
private theorem concrete_oracle_correlation : let Y := oracleResidual signal error 0
    cov[Y false, Y true; modelLaw] / √(cov[Y false, Y false; modelLaw] *
      cov[Y true, Y true; modelLaw]) = 1 / 2 := by
  dsimp only
  rw [oracleResidual_correlation_eq concreteMoments (by decide) 0 Bool.false_ne_true
    zero_lt_one zero_lt_one (by norm_num)]
  norm_num

-- Unit latent variances and common noise variance 3 turn correlation -1 into -1/4.
-- This applies the population theorem, not an assumption about corrected correlations.
example {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {A E : Fin 2 → Bool → Ω → ℝ} {σ : Bool → Bool → ℝ}
    (h : LogMoments A E σ 3 P) (hx : σ false false = 1) (hy : σ true true = 1)
    (hc : σ false true = -1) :
    ProbabilityTheory.covariance (oracleResidual A E 0 false) (oracleResidual A E 0 true) P /
      √(ProbabilityTheory.covariance (oracleResidual A E 0 false) (oracleResidual A E 0 false) P *
        ProbabilityTheory.covariance (oracleResidual A E 0 true) (oracleResidual A E 0 true) P) =
      -1 / 4 := by
  rw [oracleResidual_correlation_eq h (by decide) 0 Bool.false_ne_true (by simp [hx]) (by simp [hy])
    (by norm_num)]
  norm_num [hx, hy, hc]

-- End to end: two column-centered samples (-3,-1), (3,1), equal known variances,
-- both features present. Row correction reverses the positive association of the raw logs.
private def observations (i j : Bool) : ℝ :=
  (if i then 1 else -1) * (if j then 1 else 3)

example : estimatedCorrelation (fun _ : Bool ↦ {false, true}) (fun _ _ ↦ 1)
    observations false true = -1 := by
  norm_num [estimatedCorrelation, availableCorrelation, availableCovariance, centered,
    estimatedResidual, precisionWeight, expect_eq_sum_div_card, observations, Fintype.univ_bool,
    Finset.filter_insert, Finset.filter_singleton]

-- Ranking the corrected columns (rather than the raw columns) also gives -1 here.
example : estimatedRankCorrelation (fun _ : Bool ↦ {false, true}) (fun _ _ ↦ 1)
    observations false true = -1 := by
  have hpanel : (fun j : Bool ↦ univ.filter (fun _i : Bool ↦ j ∈ ({false, true} : Finset Bool))) =
      fun _ ↦ ({false, true} : Finset Bool) := by
    funext j; cases j <;> decide
  unfold estimatedRankCorrelation
  rw [hpanel]
  norm_num [availableCorrelation, availableCovariance, centered, midrank, estimatedResidual,
    precisionWeight, expect_eq_sum_div_card, observations, Finset.filter_insert, filter_singleton]

-- For an empty support, or a singleton with zero input variance, the offset is not removed.
example (s : ℝ) : estimatedResidual (∅ : Finset Unit) (fun _ ↦ 1) (fun _ ↦ s) () = s ∧
    estimatedResidual {()} (fun _ ↦ 0) (fun _ ↦ s) () = s := by
  simp [estimatedResidual, precisionWeight]

-- When the centered noise contribution 3/2 is known, subtract it from each population
-- variance of 2. This recovers -1, not the noisy correlation -1/4.
example : (-1 / 2 : ℝ) / √((2 - 3 / 2) * (2 - 3 / 2)) = -1 := by
  convert recover_with_known_noise (k := 1 / 2) (vx := 1) (vy := 1) (ν := 3) (c := -1)
    (by norm_num) zero_lt_one zero_lt_one using 1 <;> norm_num

-- With one feature, normalization removes its whole row; the estimate need not recover truth.
example (b : Bool → Unit → ℝ) : estimatedCorrelation (fun _ ↦ {()}) (fun _ _ ↦ 1) b () () = 0 := by
  simp [estimatedCorrelation, availableCorrelation, availableCovariance, centered,
    estimatedResidual, precisionWeight]
