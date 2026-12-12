/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PICS
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the PICS signal model and posterior

The constant is `k = 6.4`. The signal law has mean `r² s` and variance `(1 - r ^ k) s / 4`, with
no truncation of the square root. It is a point mass at `s` for `r = 1`. On two candidates with
likelihoods `1/2` and `1/4`, the posterior is `2/3` and `1/3`. A candidate with zero likelihood
gets posterior zero, and equal likelihoods give the uniform posterior.
-/

namespace DomainsTest.Biology.StatisticalGenetics.PICS

open Domains.Biology.StatisticalGenetics.PICS
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

example : ldExponent = 6.4 := by norm_num [ldExponent]

-- The square root is applied to a nonnegative number: the variance is `(1 - r ^ k) s / 4`.
example (r : I) (s : ℝ≥0) : signalSD r s ^ 2 = (1 - (r : ℝ) ^ ldExponent) * s / 4 := by
  have hk : 0 ≤ ldExponent := by norm_num [ldExponent]
  have hr : (r : ℝ) ^ ldExponent ≤ 1 := Real.rpow_le_one r.2.1 r.2.2 hk
  rw [signalSD, div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt s.coe_nonneg]
  ring

-- Uncorrelated SNPs: mean zero and standard deviation `√s / 2`.
example (s : ℝ≥0) : signalSD 0 s = Real.sqrt s / 2 := by
  rw [signalSD, Set.Icc.coe_zero, Real.zero_rpow (by norm_num [ldExponent]), sub_zero,
    Real.sqrt_one, one_mul]

-- The mean of the signal law is `r² s`.
example {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (likelihood : ι → I) (h : 0 < ∑ B, (likelihood B : ℝ)) (r : I) (s : ℝ≥0) :
    ∫ x, x ∂((model likelihood h).signalLaw r s : Measure ℝ) = (r : ℝ) ^ 2 * s :=
  integral_id_gaussianReal

-- Perfect LD: the signal is the causal signal `s` itself.
example {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (likelihood : ι → I) (h : 0 < ∑ B, (likelihood B : ℝ)) (s : ℝ≥0) :
    ((model likelihood h).signalLaw 1 s : Measure ℝ) = Measure.dirac (s : ℝ) := by
  change gaussianReal _ _ = _
  have : (⟨signalSD 1 s ^ 2, sq_nonneg _⟩ : ℝ≥0) = (0 : ℝ≥0) :=
    NNReal.eq (by simp [signalSD]; rfl)
  rw [this, gaussianReal_zero_var, Set.Icc.coe_one, one_pow, one_mul]

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

private noncomputable def twoLikelihoods : Fin 2 → I := ![half, quarter]

private theorem twoLikelihoods_pos : 0 < ∑ B, (twoLikelihoods B : ℝ) := by
  norm_num [twoLikelihoods, half, quarter, Fin.sum_univ_two]

-- Equal prior probabilities on two candidates.
example (B : Fin 2) : ((model twoLikelihoods twoLikelihoods_pos).prior {B} : ℝ) = 1 / 2 := by
  change (uniformPrior (Fin 2) {B}).toReal = _
  rw [uniformPrior_singleton]
  norm_num

-- Likelihoods `1/2` and `1/4` give posteriors `2/3` and `1/3`.
example : ((model twoLikelihoods twoLikelihoods_pos).posterior {0} : ℝ) = 2 / 3 := by
  rw [posterior_singleton]
  norm_num [twoLikelihoods, half, quarter, Fin.sum_univ_two]

example : ((model twoLikelihoods twoLikelihoods_pos).posterior {1} : ℝ) = 1 / 3 := by
  rw [posterior_singleton]
  norm_num [twoLikelihoods, half, quarter, Fin.sum_univ_two]

-- A candidate under which the lead event is impossible has posterior zero.
example : ((model ![half, 0] (by norm_num [half, Fin.sum_univ_two])).posterior {1} : ℝ) = 0 := by
  rw [posterior_singleton]
  simp

-- Equal likelihoods give the uniform posterior.
example (B : Fin 3) :
    ((model (fun _ : Fin 3 => quarter) (by norm_num [quarter])).posterior {B} : ℝ) = 1 / 3 := by
  rw [posterior_singleton]
  norm_num [quarter]

end DomainsTest.Biology.StatisticalGenetics.PICS
