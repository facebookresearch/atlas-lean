/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.SumHer
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Heritability-model-informed effect-size priors for polygenic prediction

For standardized genotypes of `m` SNPs and an estimate `e j` of the expected heritability of
SNP `j` under a chosen heritability model — for instance `perSnpHeritability` of
`Domains.Biology.StatisticalGenetics.SumHer` — Q. Zhang, F. Privé, B. Vilhjálmsson and
D. Speed scale each prior family by `e j`:

* lasso: `β j ~ DE(λ / √(e j))`;
* ridge: `β j ~ N(0, v · e j)`;
* Bolt: `β j ~ p N(0, ((1 − f²)/p) e j) + (1 − p) N(0, (f²/(1 − p)) e j)`;
* BayesR: `β j ~ π₁ δ₀ + π₂ N(0, s e j/100) + π₃ N(0, s e j/10) + π₄ N(0, s e j)` with
  `∑ πᵢ = 1` and `s = (π₂/100 + π₃/10 + π₄)⁻¹`.

The normalising constants are chosen so that `E[β j²] = e j` for the individual-level ridge,
Bolt and BayesR priors, which is what this module records: the prior variance of each effect
matches its expected heritability, the relative shrinkage of SNPs follows `e j`, and the
constant-`e` case (the GCTA Model) recovers the standard tools.

This module states the prior variances and their normalisation as algebra on the mixture
weights; it does not formalise the fitting procedures (coordinate descent with warm starts
for the individual-level lasso, variational Bayes for the others, over sliding genomic
windows with summary statistics), which are algorithmic and carry no mathematical statement
on the page.

## Main definitions

* `residualVariance`: `σ_e² = 1 − ∑ j, e j`.
* `lassoRate`: the double-exponential rate `λ / √(e j)`.
* `ridgeVariance`, `boltVariances`, `boltWeights`, `bayesRVariances`, `bayesRWeights`,
  `bayesRScale`: the per-family variances and weights.
* `mixtureSecondMoment`: the second moment `∑ i, w i * v i` of a centred Gaussian mixture.
* `boltPrior`, `bayesRPrior`: the two- and four-component mixtures as measures.

## Main results

* `ridge_secondMoment`: the individual-level ridge prior (`v = 1`) has `E[β j²] = e j`.
* `bolt_secondMoment`: the Bolt mixture has `E[β j²] = e j`.
* `bayesR_secondMoment`: the BayesR mixture has `E[β j²] = e j`.
* `bolt_half_eq_ridge`: the ridge prior is the Bolt prior at `p = f² = 1/2`.
* `relativeShrinkage`: all three variances scale linearly in `e j`, so their ratios between
  SNPs are the ratios of the `e j`.
* `ridgePrior_variance`, `boltPrior_variance`, `bayesRPrior_variance`: the three priors, as
  actual measures, have second moment `e j` — the Gaussian second moment is its variance and
  the mixtures integrate componentwise.

Everything the page states about the priors is proved here; there is no wanted statement. The
page's fitting procedures are algorithmic and carry no mathematical statement, as the note
above records.

## References

* Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of complex
  traits from individual-level data or summary statistics", *Nature Communications* 12
  (2021), 4192, Methods ("New prediction tools"), equations (1) and (4),
  <https://doi.org/10.1038/s41467-021-24485-y>.
-/

open Finset

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.HeritabilityInformedPriors

/-- **The residual variance** `σ_e² = 1 − ∑ j, e j` of the phenotype model
`Y ~ N(Xβ, σ_e² I)` for standardized genotypes.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def residualVariance {m : ℕ} (e : Fin m → ℝ) : ℝ := 1 - ∑ j, e j

/-- **The lasso rate** `λ / √(e j)` of the double-exponential prior on SNP `j`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def lassoRate {m : ℕ} (lam : ℝ) (e : Fin m → ℝ) (j : Fin m) : ℝ :=
  lam / Real.sqrt (e j)

/-- **The ridge prior variance** `v · e j`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def ridgeVariance {m : ℕ} (v : ℝ) (e : Fin m → ℝ) (j : Fin m) : ℝ := v * e j

/-- **The second moment of a centred Gaussian mixture** with weights `w` and component
variances `v`: `∑ i, w i * v i`. A point mass at `0` is the component with variance `0`. -/
noncomputable def mixtureSecondMoment {K : ℕ} (w v : Fin K → ℝ) : ℝ := ∑ i, w i * v i

/-- **The Bolt mixture weights** `(p, 1 − p)`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
def boltWeights (p : ℝ) : Fin 2 → ℝ := ![p, 1 - p]

/-- **The Bolt component variances** `(((1 − f²)/p) e j, (f²/(1 − p)) e j)`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def boltVariances {m : ℕ} (p f2 : ℝ) (e : Fin m → ℝ) (j : Fin m) : Fin 2 → ℝ :=
  ![(1 - f2) / p * e j, f2 / (1 - p) * e j]

/-- **The BayesR scale** `s = (π₂/100 + π₃/10 + π₄)⁻¹`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def bayesRScale (π : Fin 4 → ℝ) : ℝ :=
  (π 1 / 100 + π 2 / 10 + π 3)⁻¹

/-- **The BayesR mixture weights** `π`. -/
def bayesRWeights (π : Fin 4 → ℝ) : Fin 4 → ℝ := π

/-- **The BayesR component variances** `(0, s e j/100, s e j/10, s e j)`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def bayesRVariances {m : ℕ} (π : Fin 4 → ℝ) (e : Fin m → ℝ) (j : Fin m) :
    Fin 4 → ℝ :=
  ![0, bayesRScale π * e j / 100, bayesRScale π * e j / 10, bayesRScale π * e j]

/-- **The individual-level ridge prior has `E[β j²] = e j`**, since `v = 1` there.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem ridge_secondMoment {m : ℕ} (e : Fin m → ℝ) (j : Fin m) :
    ridgeVariance 1 e j = e j := by
  rw [ridgeVariance, one_mul]

/-- **The Bolt prior has `E[β j²] = e j`**: `p · ((1 − f²)/p) e j + (1 − p) · (f²/(1 − p)) e j
= e j`, which is how the normalising constants are chosen.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools") and the remark that the weights normalise the variance. -/
theorem bolt_secondMoment {m : ℕ} {p f2 : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (e : Fin m → ℝ)
    (j : Fin m) :
    mixtureSecondMoment (boltWeights p) (boltVariances p f2 e j) = e j := by
  have hp1' : (1 : ℝ) - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  rw [mixtureSecondMoment, boltWeights, boltVariances, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- **The BayesR prior has `E[β j²] = e j`**: with `s = (π₂/100 + π₃/10 + π₄)⁻¹`, the
mixture's second moment `s(π₂/100 + π₃/10 + π₄) e j` is `e j`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools") and the remark that the scale normalises the variance. -/
theorem bayesR_secondMoment {m : ℕ} {π : Fin 4 → ℝ}
    (hπ : π 1 / 100 + π 2 / 10 + π 3 ≠ 0) (e : Fin m → ℝ) (j : Fin m) :
    mixtureSecondMoment (bayesRWeights π) (bayesRVariances π e j) = e j := by
  rw [mixtureSecondMoment, bayesRWeights, bayesRVariances, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  rw [bayesRScale]
  set S : ℝ := π 1 / 100 + π 2 / 10 + π 3 with hS
  have hmul : S⁻¹ * S = 1 := inv_mul_cancel₀ hπ
  have hgoal : π 0 * 0 + π 1 * (S⁻¹ * e j / 100) + π 2 * (S⁻¹ * e j / 10)
      + π 3 * (S⁻¹ * e j) = (S⁻¹ * S) * e j := by rw [hS]; ring
  rw [hgoal, hmul, one_mul]

/-- **The ridge prior is the Bolt prior at `p = f² = 1/2`**: both components then have
variance `e j`, so the mixture is the single Gaussian `N(0, e j)`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), the remark that the ridge case is the Bolt prior at
`p = f² = 1/2`. -/
theorem bolt_half_eq_ridge {m : ℕ} (e : Fin m → ℝ) (j : Fin m) (i : Fin 2) :
    boltVariances (1 / 2) (1 / 2) e j i = ridgeVariance 1 e j := by
  fin_cases i <;> · rw [boltVariances, ridgeVariance]; norm_num

/-- **The relative shrinkage of two SNPs follows their expected heritabilities.** Each prior
variance is a fixed multiple of `e j`, so the ratio between SNPs `j` and `l` is the ratio of
`e j` to `e l`; here stated as the cross-multiplied identity, which needs no nonvanishing
hypothesis.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), the remark that relative shrinkage follows `e_j`. -/
theorem relativeShrinkage {m : ℕ} (v : ℝ) (e : Fin m → ℝ) (j l : Fin m) :
    ridgeVariance v e j * e l = ridgeVariance v e l * e j := by
  rw [ridgeVariance, ridgeVariance]; ring

/-- **The constant-heritability case recovers the unscaled tools.** When every SNP has the
same expected heritability `c` (the GCTA Model), the ridge prior variance is the constant
`v c`, independent of the SNP.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), the remark that the GCTA Model recovers the standard
tools. -/
theorem ridgeVariance_const {m : ℕ} (v c : ℝ) (j : Fin m) :
    ridgeVariance v (fun _ => c) j = v * c := rfl

/-! ### The priors as laws -/

/-- **The second moment of a centred Gaussian** is its variance. -/
theorem integral_sq_gaussianReal (v : NNReal) :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = (v : ℝ) := by
  have hm : MeasureTheory.MemLp id 2 (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)
  have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := v)
  rw [ProbabilityTheory.variance_eq_sub hm] at hvar
  simp only [Pi.pow_apply, id_eq, ProbabilityTheory.integral_id_gaussianReal] at hvar
  simpa using hvar

/-- The square is integrable against a centred Gaussian. -/
private theorem integrable_sq_gaussianReal (v : NNReal) :
    MeasureTheory.Integrable (fun x : ℝ => x ^ 2)
      (ProbabilityTheory.gaussianReal 0 v) := by
  have hm : MeasureTheory.MemLp id 2 (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)
  simpa [← MeasureTheory.memLp_one_iff_integrable] using hm.integrable_sq

/-- **The ridge prior is the centred Gaussian of variance `v · e j`**, whose second moment is
`ridgeVariance v e j`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), equation (1). -/
theorem ridgePrior_variance {m : ℕ} {v : ℝ} (e : Fin m → ℝ) (j : Fin m) (σ2 : NNReal)
    (hσ2 : (σ2 : ℝ) = ridgeVariance v e j) :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 σ2) = ridgeVariance v e j := by
  rw [integral_sq_gaussianReal, hσ2]

/-- **The Bolt prior**: the two-Gaussian mixture with weights `p`, `1 − p` and the component
variances of `boltVariances`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), equation (1). -/
noncomputable def boltPrior (p : ℝ) (σ0 σ1 : NNReal) : MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal p) • ProbabilityTheory.gaussianReal 0 σ0 +
    (ENNReal.ofReal (1 - p)) • ProbabilityTheory.gaussianReal 0 σ1

/-- **The Bolt prior's second moment is `e j`**: it is the mixture second moment the
weights and variances give, which `bolt_secondMoment` computes.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), equation (1). -/
theorem boltPrior_variance {m : ℕ} {p f2 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpne : p ≠ 0)
    (hp1ne : p ≠ 1) (e : Fin m → ℝ) (j : Fin m) (σ0 σ1 : NNReal)
    (hσ0 : (σ0 : ℝ) = boltVariances p f2 e j 0)
    (hσ1 : (σ1 : ℝ) = boltVariances p f2 e j 1) :
    ∫ x : ℝ, x ^ 2 ∂(boltPrior p σ0 σ1) = e j := by
  have h1p : (0 : ℝ) ≤ 1 - p := by linarith
  have hs0 := (integrable_sq_gaussianReal σ0).smul_measure
    (show ENNReal.ofReal p ≠ ⊤ by simp)
  have hs1 := (integrable_sq_gaussianReal σ1).smul_measure
    (show ENNReal.ofReal (1 - p) ≠ ⊤ by simp)
  rw [boltPrior, MeasureTheory.integral_add_measure hs0 hs1,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    integral_sq_gaussianReal, integral_sq_gaussianReal, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal h1p, hσ0, hσ1]
  have hmix := bolt_secondMoment (p := p) (f2 := f2) hpne hp1ne e j
  rw [mixtureSecondMoment, boltWeights, Fin.sum_univ_two] at hmix
  simpa using hmix

/-- **The BayesR prior**: the four-component mixture of a point mass at `0` and three centred
Gaussians, with weights `π`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), equation (4). -/
noncomputable def bayesRPrior (π : Fin 4 → ℝ) (σ1 σ2 σ3 : NNReal) :
    MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal (π 0)) • MeasureTheory.Measure.dirac 0 +
    ((ENNReal.ofReal (π 1)) • ProbabilityTheory.gaussianReal 0 σ1 +
      ((ENNReal.ofReal (π 2)) • ProbabilityTheory.gaussianReal 0 σ2 +
        (ENNReal.ofReal (π 3)) • ProbabilityTheory.gaussianReal 0 σ3))

/-- **The BayesR prior's second moment is `e j`**, the value `bayesR_secondMoment` computes:
the point mass contributes nothing and the three Gaussians contribute their variances.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), equation (4). -/
theorem bayesRPrior_variance {m : ℕ} {π : Fin 4 → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ : π 1 / 100 + π 2 / 10 + π 3 ≠ 0) (e : Fin m → ℝ) (j : Fin m)
    (σ1 σ2 σ3 : NNReal)
    (hσ1 : (σ1 : ℝ) = bayesRVariances π e j 1)
    (hσ2 : (σ2 : ℝ) = bayesRVariances π e j 2)
    (hσ3 : (σ3 : ℝ) = bayesRVariances π e j 3) :
    ∫ x : ℝ, x ^ 2 ∂(bayesRPrior π σ1 σ2 σ3) = e j := by
  have hd : MeasureTheory.Integrable (fun x : ℝ => x ^ 2)
      ((ENNReal.ofReal (π 0)) • MeasureTheory.Measure.dirac (0 : ℝ)) :=
    (MeasureTheory.integrable_dirac (f := fun x : ℝ => x ^ 2) (a := (0:ℝ))
      (by simp)).smul_measure (by simp)
  have hs : ∀ (c : ℝ) (σ : NNReal), MeasureTheory.Integrable (fun x : ℝ => x ^ 2)
      ((ENNReal.ofReal c) • ProbabilityTheory.gaussianReal 0 σ) := fun c σ =>
    (integrable_sq_gaussianReal σ).smul_measure (by simp)
  rw [bayesRPrior, MeasureTheory.integral_add_measure hd
      (((hs (π 1) σ1).add_measure ((hs (π 2) σ2).add_measure (hs (π 3) σ3)))),
    MeasureTheory.integral_add_measure (hs (π 1) σ1)
      ((hs (π 2) σ2).add_measure (hs (π 3) σ3)),
    MeasureTheory.integral_add_measure (hs (π 2) σ2) (hs (π 3) σ3)]
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, integral_sq_gaussianReal, integral_sq_gaussianReal,
    integral_sq_gaussianReal]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (hπ0 1), ENNReal.toReal_ofReal (hπ0 2),
    ENNReal.toReal_ofReal (hπ0 3), hσ1, hσ2, hσ3]
  have hmix := bayesR_secondMoment (π := π) hπ e j
  rw [mixtureSecondMoment, bayesRWeights, Fin.sum_univ_four] at hmix
  simp only [bayesRVariances, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hmix ⊢
  linarith [hmix]

end Domains.Biology.StatisticalGenetics.HeritabilityInformedPriors
