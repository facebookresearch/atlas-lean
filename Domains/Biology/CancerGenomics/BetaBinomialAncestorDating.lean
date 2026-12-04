/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bayesian.BetaBinomial
public import MathlibExt.Probability.Distributions.BetaVariance
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.Probability.Distributions.BetaMoments
import MathlibExt.Probability.Distributions.BinomialEventCount
import Mathlib.Tactic.FieldSimp

/-!
# Beta-binomial dating of a last common ancestor cell

Two lesions of one patient, a precursor `j` and a later lesion `k` diagnosed at age `t_k > 0`,
descend from a last common ancestor cell born at an unknown age `t_j` with `0 ≤ t_j ≤ t_k`.
Somatic passenger mutations (sequence and structural) accumulate along the cell lineage at a
constant rate per unit time. Let `n_k` be the number of somatic mutations of the founder cell of
lesion `k`, and `n_j ≤ n_k` the number of those also present in lesion `j`: the mutations that arose
before the common ancestor (loss and sampling error are ignored).

**Likelihood.** If the arrival times of the `n_k` mutations are independent and uniform on
`[0, t_k]`, each predates `t_j` with probability `t_j / t_k`, so the shared count is binomial:
`n_j ~ Bin(n_k, t_j / t_k)` (`hasLaw_ncard_lt_binomial`).

**Posterior.** With the conjugate prior `r = t_j / t_k ~ Beta(a, b)`, `a, b > 0`, the joint law of
`(r, n_j)` given `n_k` is `jointLaw a b n_k`: `r ~ Beta(a, b)` and, given `r`, `n_j ~ Bin(n_k, r)`,
with the binomial likelihood kernel `Cslib.MachineLearning.Bayesian.binomialKernel`. The posterior
law of `r` is its conditional law given the observed count (`ratioPosterior`), and that of the birth
age `t_j = t_k r` its image (`agePosterior`). For `n_j ≤ n_k`:

* `r | n_j, n_k ~ Beta(a + n_j, b + n_k - n_j)` (`ratioPosterior_eq`), which is also the posterior
  kernel `κ†μ` of the beta-binomial model at `n_j` (`ratioPosterior_eq_posterior`);
* `E[t_j | n_j, n_k] = t_k (a + n_j) / (a + b + n_k)` (`integral_agePosterior`) and
  `Var[t_j | n_j, n_k] = t_k ^ 2 (a + n_j) (b + n_k - n_j) / ((a + b + n_k) ^ 2 (a + b + n_k + 1))`
  (`variance_agePosterior`);
* the posterior probabilities of `x ≤ t_j ≤ y` and of `c ≤ t_k - t_j ≤ d` are those of rescaled
  intervals under `Beta(a + n_j, b + n_k - n_j)`, so credible intervals for `t_j` and for
  `t_k - t_j` come from Beta quantiles (`agePosterior_Icc`, `agePosterior_sub_mem_Icc`);
* the prior acts as `a` shared and `b` private pseudo-mutations: updating `Beta(a, b)` by one set of
  counts and then by another gives the update by the pooled counts (`ratioPosterior_update`).

**Concentration.** As `n_k → ∞` with `n_j / n_k → f` (then `f ∈ [0, 1]`), the
posterior mean tends to `f t_k`, the posterior variance to `0`, and for every `ε > 0` the posterior
probability of `|t_j - f t_k| ≥ ε` to `0` (`tendsto_integral_agePosterior`,
`tendsto_variance_agePosterior`, `tendsto_agePosterior_le_abs_sub`).

**Three lesions `j → k → l`.** For lesions in linear order, with the last one `l` diagnosed at age
`t_l`, let the founder cell of `l` carry `n_l` somatic mutations, of which `n_k` are also present in
`k` and, among those, `n_j` also in `j` (so `n_j ≤ n_k ≤ n_l`). The pair `(n_k, n_l)` dates `t_k`
against `t_l` and the pair `(n_j, n_k)` dates `t_j` against `t_k`: the posterior law of `t_k` is
`agePosterior t_l a₂ b₂ n_l n_k`, and the marginal posterior law of `t_j` (`chainAgePosterior`)
integrates the conditional posterior `agePosterior t_k a₁ b₁ n_k n_j` of `t_j` given `t_k` over it,
and by the law of total expectation
`E[t_j] = t_l · (a₁ + n_j) / (a₁ + b₁ + n_k) · (a₂ + n_k) / (a₂ + b₂ + n_l)`
(`integral_chainAgePosterior`).

Conventions: counts are natural numbers; `ratioPosterior a b n_k n_j` is the zero measure when
`n_j > n_k`, an event of probability zero (`ratioPosterior_of_lt`). The mean and variance
identities hold for every real `t_k`; the interval and support statements assume `t_k > 0`, as the
model does. Statements about posterior laws assume `a, b > 0` (otherwise `Beta(a, b)` is not a
probability measure).

Source: S. I. Labidi-Galy, E. Papp, D. Hallberg, N. Niknafs, V. Adleff, M. Noe, R. Bhattacharya,
M. Novak, S. Jones, J. Phallen, C. A. Hruban et al., “High grade serous ovarian carcinomas
originate in the fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary
timeline of ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”
(following S. Jones et al., Proc. Natl. Acad. Sci. USA 105 (2008), 4283–4288).
<https://doi.org/10.1038/s41467-017-00962-1>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open Cslib.MachineLearning.Bayesian (binomialKernel binomialKernel_comp_betaMeasure
  posterior_binomialKernel_betaMeasure withDensity_binomialKernel)
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.BetaBinomialAncestorDating

/-! ### The binomial likelihood -/

/-- **Binomial likelihood of the shared count.** Let `0 ≤ t_j ≤ t_k` with `t_k > 0`, and let the
arrival times `U_1, …, U_{n_k}` of the `n_k` mutations of the founder cell of lesion `k` be
independent measurable random variables, each uniform on `[0, t_k]`. Then the number
`n_j = #{i | U_i < t_j}` of them that arose before the common ancestor's birth at age `t_j` has the
binomial law `Bin(n_k, t_j / t_k)`.

Source: Labidi-Galy et al. (2017), Methods, “Estimating an evolutionary timeline”. -/
theorem hasLaw_ncard_lt_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {nk : ℕ}
    {U : Fin nk → Ω → ℝ} {tj tk : ℝ} (htj : 0 ≤ tj) (hjk : tj ≤ tk) (htk : 0 < tk)
    (hU : ∀ i, Measurable (U i)) (hind : iIndepFun U P)
    (hunif : ∀ i, pdf.IsUniform (U i) (Icc 0 tk) P) :
    HasLaw (fun ω => {i | U i ω < tj}.ncard)
      (binomial nk ⟨tj / tk, div_nonneg htj htk.le, (div_le_one₀ htk).2 hjk⟩) P := by
  have hE : ∀ i, MeasurableSet (U i ⁻¹' Iio tj) := fun i => hU i measurableSet_Iio
  have hEind : iIndepSet (fun i => U i ⁻¹' Iio tj) P :=
    (iIndepSet_iff_meas_biInter hE).2 fun S =>
      hind.measure_inter_preimage_eq_mul S fun _ _ => measurableSet_Iio
  have hset : Icc 0 tk ∩ Iio tj = Ico 0 tj := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩
      exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, by linarith⟩, h⟩
  have hp : ∀ i, P.real (U i ⁻¹' Iio tj) = tj / tk := by
    intro i
    rw [measureReal_def, (hunif i).measure_preimage measurableSet_Iio, hset, Real.volume_Ico,
      Real.volume_Icc, sub_zero, sub_zero, ENNReal.toReal_div, ENNReal.toReal_ofReal htj,
      ENNReal.toReal_ofReal htk.le]
  exact hEind.hasLaw_ncard_binomial hE hp

/-! ### The conjugate model and its posterior -/

/-- The joint law of the ratio `r = t_j / t_k` and the shared count `n_j`, given `n_k`: the prior
`r ~ Beta(a, b)` and, given `r`, `n_j ~ Bin(n_k, r)`, a measure on `ℝ × ℕ`. -/
noncomputable def jointLaw (a b : ℝ) (nk : ℕ) : Measure (ℝ × ℕ) :=
  betaMeasure a b ⊗ₘ binomialKernel nk

/-- The posterior law of the ratio `r = t_j / t_k` given that `n_j` of the `n_k` mutations of the
founder cell of lesion `k` are shared with lesion `j`: the conditional law of `r` under
`jointLaw a b n_k` given the event that the shared count is `n_j`. It is the zero measure when that
event has probability zero (`n_j > n_k`). -/
noncomputable def ratioPosterior (a b : ℝ) (nk nj : ℕ) : Measure ℝ :=
  ((jointLaw a b nk)[|Prod.snd ⁻¹' {nj}]).map Prod.fst

/-- The posterior law of the birth age `t_j = t_k r` of the last common ancestor cell, for the
diagnosis age `t_k` of lesion `k`: the image of `ratioPosterior a b n_k n_j` under `r ↦ t_k r`. -/
noncomputable def agePosterior (tk a b : ℝ) (nk nj : ℕ) : Measure ℝ :=
  (ratioPosterior a b nk nj).map (tk * ·)

/-- For `a, b > 0`, the joint law of the ratio and the shared count is a probability measure. -/
theorem isProbabilityMeasure_jointLaw {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (nk : ℕ) :
    IsProbabilityMeasure (jointLaw a b nk) := by
  have := isProbabilityMeasureBeta ha hb
  unfold jointLaw
  infer_instance

instance (a b : ℝ) (nk nj : ℕ) : IsFiniteMeasure (ratioPosterior a b nk nj) := by
  unfold ratioPosterior
  infer_instance

instance (tk a b : ℝ) (nk nj : ℕ) : IsFiniteMeasure (agePosterior tk a b nk nj) := by
  unfold agePosterior
  infer_instance

/-- **Joint masses of the ratio and the shared count.** For `a, b > 0`, natural `n_k, n_j` and a
measurable `A ⊆ ℝ`, `jointLaw a b n_k` gives the event `{r ∈ A, shared count = n_j}` the mass
`C(n_k, n_j) B(a + n_j, b + (n_k - n_j)) / B(a, b) · Beta(a + n_j, b + (n_k - n_j))(A)`, where `B`
is the beta function and `n_k - n_j` is natural subtraction (both sides vanish for `n_j > n_k`). -/
theorem jointLaw_prod_singleton {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (nk nj : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    jointLaw a b nk (A ×ˢ {nj}) =
      ENNReal.ofReal (nk.choose nj * (beta (a + nj) (b + (nk - nj : ℕ)) / beta a b)) *
        betaMeasure (a + nj) (b + (nk - nj : ℕ)) A := by
  have := isProbabilityMeasureBeta ha hb
  rw [jointLaw, Measure.compProd_apply_prod hA (measurableSet_singleton nj),
    ← withDensity_apply (fun r => binomialKernel nk r {nj}) hA, withDensity_binomialKernel ha hb,
    smul_apply, smul_eq_mul]

/-- **Beta-binomial evidence of the shared count.** For `a, b > 0` the shared count has the
beta-binomial law under `jointLaw a b n_k`:
`P(n_j) = C(n_k, n_j) a⁽ⁿʲ⁾ b⁽ⁿᵏ⁻ⁿʲ⁾ / (a + b)⁽ⁿᵏ⁾`, with rising factorials
`x⁽ᵐ⁾ = x (x + 1) ⋯ (x + m - 1)` (zero for `n_j > n_k`). -/
theorem jointLaw_snd_singleton {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (nk nj : ℕ) :
    (jointLaw a b nk).snd {nj} = ENNReal.ofReal (betaBinomialPMF nk a b nj) := by
  have := isProbabilityMeasureBeta ha hb
  rw [jointLaw, Measure.snd_compProd, binomialKernel_comp_betaMeasure ha hb,
    choose_mul_beta_div_beta_eq_betaBinomialPMF ha hb]

/-- **Conjugate posterior.** For `a, b > 0` and `n_j ≤ n_k`, the posterior law of
`r = t_j / t_k` is `Beta(a + n_j, b + n_k - n_j)`.

Source: Labidi-Galy et al. (2017), Methods, “Estimating an evolutionary timeline”. -/
theorem ratioPosterior_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ} (h : nj ≤ nk) :
    ratioPosterior a b nk nj = betaMeasure (a + nj) (b + nk - nj) := by
  have := isProbabilityMeasureBeta (α := a + nj) (β := b + (nk - nj : ℕ)) (by positivity)
    (by positivity)
  set c := ENNReal.ofReal (nk.choose nj * (beta (a + nj) (b + (nk - nj : ℕ)) / beta a b)) with hc
  have hS : MeasurableSet (Prod.snd ⁻¹' {nj} : Set (ℝ × ℕ)) :=
    measurable_snd (measurableSet_singleton nj)
  have hmass : jointLaw a b nk (Prod.snd ⁻¹' {nj}) = c := by
    rw [← univ_prod, jointLaw_prod_singleton ha hb nk nj MeasurableSet.univ, measure_univ,
      mul_one]
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos h))
    (div_pos (beta_pos (by positivity) (by positivity)) (beta_pos ha hb)))).ne'
  have key : ratioPosterior a b nk nj = betaMeasure (a + nj) (b + (nk - nj : ℕ)) := by
    ext A hA
    rw [ratioPosterior, Measure.map_apply measurable_fst hA, cond_apply hS, hmass, inter_comm,
      ← Set.prod_eq, jointLaw_prod_singleton ha hb nk nj hA, ← hc, ← mul_assoc,
      ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
  rw [key, Nat.cast_sub h, ← add_sub_assoc]

/-- For `a, b > 0` and `n_j ≤ n_k`, the posterior law `ratioPosterior a b n_k n_j` of
`r = t_j / t_k` is the posterior kernel `κ†μ` of the binomial likelihood `κ = binomialKernel n_k`
under the prior `μ = Beta(a, b)`, evaluated at the observed shared count `n_j`. -/
theorem ratioPosterior_eq_posterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ}
    (h : nj ≤ nk) :
    haveI := isProbabilityMeasureBeta ha hb
    ratioPosterior a b nk nj = ((binomialKernel nk)†(betaMeasure a b)) nj := by
  have := isProbabilityMeasureBeta ha hb
  rw [posterior_binomialKernel_betaMeasure ha hb h, ratioPosterior_eq ha hb h, Nat.cast_sub h,
    ← add_sub_assoc]

/-- For `n_j > n_k` the observation has probability zero and `ratioPosterior a b n_k n_j` is the
zero measure (the convention of `ProbabilityTheory.cond`). -/
theorem ratioPosterior_of_lt (a b : ℝ) {nk nj : ℕ} (h : nk < nj) :
    ratioPosterior a b nk nj = 0 := by
  have hz : ∀ r, binomialKernel nk r {nj} = 0 := fun r => by
    change binomial nk _ {nj} = 0
    rw [binomial_singleton, Nat.choose_eq_zero_of_lt h]
    simp
  have : SFinite (betaMeasure a b) := by
    unfold betaMeasure
    infer_instance
  have h0 : jointLaw a b nk (Prod.snd ⁻¹' {nj}) = 0 := by
    rw [jointLaw, ← univ_prod, Measure.compProd_apply_prod MeasurableSet.univ
      (measurableSet_singleton nj)]
    simp [hz]
  rw [ratioPosterior, cond_eq_zero_of_meas_eq_zero h0, Measure.map_zero]

/-- For `a, b > 0` and `n_j ≤ n_k`, the posterior mean of `r = t_j / t_k` is
`(a + n_j) / (a + b + n_k)`. -/
theorem integral_ratioPosterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ} (h : nj ≤ nk) :
    ∫ r, r ∂ratioPosterior a b nk nj = (a + nj) / (a + b + nk) := by
  have hnj : (nj : ℝ) ≤ nk := Nat.cast_le.mpr h
  rw [ratioPosterior_eq ha hb h, integral_id_betaMeasure (by positivity) (by linarith)]
  congr 1
  ring

/-- For `a, b > 0`, `n_j ≤ n_k` and every real `t_k`, the posterior law of `t_j` is a probability
measure. -/
theorem isProbabilityMeasure_agePosterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ}
    (h : nj ≤ nk) (tk : ℝ) : IsProbabilityMeasure (agePosterior tk a b nk nj) := by
  have hnj : (nj : ℝ) ≤ nk := Nat.cast_le.mpr h
  have := isProbabilityMeasureBeta (α := a + nj) (β := b + nk - nj) (by positivity) (by linarith)
  rw [agePosterior, ratioPosterior_eq ha hb h]
  infer_instance

/-- For `a, b > 0`, `n_j ≤ n_k` and `t_k > 0`, the posterior law of `t_j` is carried by
`(0, t_k)`. -/
theorem ae_mem_Ioo_agePosterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ} (h : nj ≤ nk)
    {tk : ℝ} (htk : 0 < tk) : ∀ᵐ x ∂agePosterior tk a b nk nj, x ∈ Ioo 0 tk := by
  rw [agePosterior, ratioPosterior_eq ha hb h,
    ae_map_iff (p := fun x => x ∈ Ioo 0 tk) (by fun_prop) measurableSet_Ioo]
  filter_upwards [ae_mem_Ioo_betaMeasure (a + nj) (b + nk - nj)] with r hr
  exact ⟨mul_pos htk hr.1, mul_lt_of_lt_one_right htk hr.2⟩

/-- **Posterior mean of the ancestor's birth age.** For `a, b > 0`, `n_j ≤ n_k` and every real
`t_k`, `E[t_j | n_j, n_k] = t_k (a + n_j) / (a + b + n_k)`.

Source: Labidi-Galy et al. (2017), Methods, “Estimating an evolutionary timeline”. -/
theorem integral_agePosterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ} (h : nj ≤ nk)
    (tk : ℝ) : ∫ x, x ∂agePosterior tk a b nk nj = tk * (a + nj) / (a + b + nk) := by
  rw [agePosterior, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_ratioPosterior ha hb h, mul_div_assoc]

/-- For `a, b > 0`, `n_j ≤ n_k`, every real `t_k` and every `p`, the identity is in `Lᵖ` of the
posterior law of `t_j`. -/
theorem memLp_id_agePosterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ} (h : nj ≤ nk)
    (tk : ℝ) (p : ℝ≥0∞) : MemLp id p (agePosterior tk a b nk nj) := by
  have hnj : (nj : ℝ) ≤ nk := Nat.cast_le.mpr h
  rw [agePosterior, ratioPosterior_eq ha hb h]
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((memLp_id_betaMeasure (by positivity) (by linarith) p).const_mul tk)

/-- **Posterior variance of the ancestor's birth age.** For `a, b > 0`, `n_j ≤ n_k` and every real
`t_k`, the posterior variance of `t_j` is `Var[t_j | n_j, n_k] = t_k ^ 2 (a + n_j) (b + n_k - n_j) /
((a + b + n_k) ^ 2 (a + b + n_k + 1))`. -/
theorem variance_agePosterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ} (h : nj ≤ nk)
    (tk : ℝ) : variance id (agePosterior tk a b nk nj) =
      tk ^ 2 * (a + nj) * (b + nk - nj) / ((a + b + nk) ^ 2 * (a + b + nk + 1)) := by
  have hnj : (nj : ℝ) ≤ nk := Nat.cast_le.mpr h
  rw [agePosterior, variance_id_map (by fun_prop)]
  change variance (fun r => tk * id r) (ratioPosterior a b nk nj) = _
  rw [variance_const_mul, ratioPosterior_eq ha hb h,
    variance_id_betaMeasure (by positivity) (by linarith),
    show a + nj + (b + nk - nj) = a + b + nk by ring]
  ring

/-- **Credible intervals for `t_j`.** For `a, b > 0`, `n_j ≤ n_k`, `t_k > 0` and all real `x, y`,
the posterior probability of `x ≤ t_j ≤ y` is the `Beta(a + n_j, b + n_k - n_j)` probability of
`[x / t_k, y / t_k]`. -/
theorem agePosterior_Icc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ} (h : nj ≤ nk)
    {tk : ℝ} (htk : 0 < tk) (x y : ℝ) :
    agePosterior tk a b nk nj (Icc x y) =
      betaMeasure (a + nj) (b + nk - nj) (Icc (x / tk) (y / tk)) := by
  have hpre : (fun r => tk * r) ⁻¹' Icc x y = Icc (x / tk) (y / tk) := by
    ext r
    simp only [mem_preimage, mem_Icc, div_le_iff₀ htk, le_div_iff₀ htk]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [agePosterior, Measure.map_apply (by fun_prop) measurableSet_Icc, ratioPosterior_eq ha hb h,
    hpre]

/-- **Credible intervals for `t_k - t_j`.** For `a, b > 0`, `n_j ≤ n_k`, `t_k > 0` and all real
`c, d`, the posterior probability of `c ≤ t_k - t_j ≤ d` is the `Beta(a + n_j, b + n_k - n_j)`
probability of `[1 - d / t_k, 1 - c / t_k]`. -/
theorem agePosterior_sub_mem_Icc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {nk nj : ℕ} (h : nj ≤ nk)
    {tk : ℝ} (htk : 0 < tk) (c d : ℝ) :
    agePosterior tk a b nk nj {x | tk - x ∈ Icc c d} =
      betaMeasure (a + nj) (b + nk - nj) (Icc (1 - d / tk) (1 - c / tk)) := by
  have hs : {x | tk - x ∈ Icc c d} = Icc (tk - d) (tk - c) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  rw [hs, agePosterior_Icc ha hb h htk, sub_div, sub_div, div_self htk.ne']

/-- **The prior as pseudo-mutations.** For `a, b > 0`, updating the prior `Beta(a, b)` by `m₁`
shared among `n₁` mutations, and then the resulting `Beta(a + m₁, b + n₁ - m₁)` by `m₂` shared
among `n₂`, gives the posterior for the pooled counts `m₁ + m₂` among `n₁ + n₂`: the prior
parameters add to the counts as `a` shared and `b` private mutations would. -/
theorem ratioPosterior_update {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n₁ m₁ n₂ m₂ : ℕ}
    (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂) :
    ratioPosterior (a + m₁) (b + n₁ - m₁) n₂ m₂ = ratioPosterior a b (n₁ + n₂) (m₁ + m₂) := by
  have hm : (m₁ : ℝ) ≤ n₁ := Nat.cast_le.mpr h₁
  rw [ratioPosterior_eq (by positivity) (by linarith) h₂,
    ratioPosterior_eq ha hb (Nat.add_le_add h₁ h₂)]
  push_cast
  congr 1 <;> ring

/-! ### Concentration as founder mutations accumulate -/

/-- If `n_j(i) ≤ n_k(i)` for every `i` and `n_j(i) / n_k(i) → f`, then `f ∈ [0, 1]`. -/
theorem mem_Icc_of_tendsto_div {nk nj : ℕ → ℕ} {f : ℝ} (hle : ∀ i, nj i ≤ nk i)
    (hf : Tendsto (fun i => (nj i : ℝ) / nk i) atTop (𝓝 f)) : f ∈ Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto hf (Eventually.of_forall fun i =>
    ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (hle i)) (Nat.cast_nonneg _)⟩)

/-- **Posterior mean tends to the molecular-clock estimate.** For `a, b > 0` and every real `t_k`,
if `n_j(i) ≤ n_k(i)`, `n_k(i) → ∞` and `n_j(i) / n_k(i) → f`, then the posterior mean of `t_j` tends
to the molecular-clock estimate `f t_k`. -/
theorem tendsto_integral_agePosterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (tk f : ℝ)
    {nk nj : ℕ → ℕ} (hle : ∀ i, nj i ≤ nk i) (hnk : Tendsto nk atTop atTop)
    (hf : Tendsto (fun i => (nj i : ℝ) / nk i) atTop (𝓝 f)) :
    Tendsto (fun i => ∫ x, x ∂agePosterior tk a b (nk i) (nj i)) atTop (𝓝 (f * tk)) := by
  have hnk' : Tendsto (fun i => (nk i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hnk
  have h0 : ∀ c : ℝ, Tendsto (fun i => c / (nk i : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop hnk'
  have hlim : Tendsto (fun i => tk * ((a / nk i + nj i / nk i) / ((a + b) / nk i + 1))) atTop
      (𝓝 (tk * ((0 + f) / (0 + 1)))) :=
    tendsto_const_nhds.mul (((h0 a).add hf).div ((h0 (a + b)).add tendsto_const_nhds)
      (by norm_num))
  rw [show tk * ((0 + f) / (0 + 1)) = f * tk by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hnk.eventually_ge_atTop 1] with i hi
  have hpos : (0 : ℝ) < nk i := by exact_mod_cast hi
  have hS : a + b + (nk i : ℝ) ≠ 0 := by positivity
  rw [integral_agePosterior ha hb (hle i)]
  field_simp

/-- **Posterior variance vanishes as founder mutations accumulate.** For `a, b > 0` and every real
`t_k`, if `n_j(i) ≤ n_k(i)` and `n_k(i) → ∞`, then the posterior variance of `t_j` tends to `0`. -/
theorem tendsto_variance_agePosterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (tk : ℝ)
    {nk nj : ℕ → ℕ} (hle : ∀ i, nj i ≤ nk i) (hnk : Tendsto nk atTop atTop) :
    Tendsto (fun i => variance id (agePosterior tk a b (nk i) (nj i))) atTop (𝓝 0) := by
  have hnk' : Tendsto (fun i => (nk i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hnk
  have hup : Tendsto (fun i => tk ^ 2 / (a + b + nk i + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_left _ (a + b) hnk'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun i => variance_nonneg _ _) fun i => ?_
  have hnj : (nj i : ℝ) ≤ nk i := Nat.cast_le.mpr (hle i)
  have hx0 : 0 ≤ a + nj i := by positivity
  have hy0 : 0 ≤ b + nk i - nj i := by linarith
  have hP : (a + nj i) * (b + nk i - nj i) ≤ (a + b + nk i) ^ 2 := by
    nlinarith [mul_nonneg hx0 hy0, sq_nonneg (a + nj i), sq_nonneg (b + nk i - nj i)]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (sq_nonneg tk))
    (by positivity : (0 : ℝ) ≤ a + b + nk i + 1)
  simp only
  rw [variance_agePosterior ha hb (hle i), div_le_div_iff₀ (by positivity) (by positivity)]
  calc tk ^ 2 * (a + nj i) * (b + nk i - nj i) * (a + b + nk i + 1)
      = tk ^ 2 * ((a + nj i) * (b + nk i - nj i)) * (a + b + nk i + 1) := by ring
    _ ≤ tk ^ 2 * (a + b + nk i) ^ 2 * (a + b + nk i + 1) := h2
    _ = tk ^ 2 * ((a + b + nk i) ^ 2 * (a + b + nk i + 1)) := by ring

/-- **Posterior concentration at the molecular-clock estimate.** For `a, b > 0` and every real
`t_k`, if `n_j(i) ≤ n_k(i)`, `n_k(i) → ∞` and `n_j(i) / n_k(i) → f`, then for every `ε > 0` the
posterior probability that `|t_j - f t_k| ≥ ε` tends to `0`: the posterior concentrates at
`t_j = f t_k`.

Source: Labidi-Galy et al. (2017), Methods, “Estimating an evolutionary timeline”. -/
theorem tendsto_agePosterior_le_abs_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (tk f : ℝ)
    {nk nj : ℕ → ℕ} (hle : ∀ i, nj i ≤ nk i) (hnk : Tendsto nk atTop atTop)
    (hf : Tendsto (fun i => (nj i : ℝ) / nk i) atTop (𝓝 f)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => agePosterior tk a b (nk i) (nj i) {x | ε ≤ |x - f * tk|}) atTop (𝓝 0) := by
  have hmean := tendsto_integral_agePosterior ha hb tk f hle hnk hf
  have hup : Tendsto (fun i => ENNReal.ofReal
      (variance id (agePosterior tk a b (nk i) (nj i)) / (ε / 2) ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_variance_agePosterior ha hb tk hle hnk).div_const ((ε / 2) ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  have hclose : ∀ᶠ i in atTop,
      |∫ x, x ∂agePosterior tk a b (nk i) (nj i) - f * tk| < ε / 2 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hmean) (ε / 2) (by positivity)
  filter_upwards [hclose] with i hi
  have := isProbabilityMeasure_agePosterior ha hb (hle i) tk
  calc agePosterior tk a b (nk i) (nj i) {x | ε ≤ |x - f * tk|}
      ≤ agePosterior tk a b (nk i) (nj i)
          {x | ε / 2 ≤ |id x - ∫ y, id y ∂agePosterior tk a b (nk i) (nj i)|} := by
        refine measure_mono fun x (hx : ε ≤ |x - f * tk|) => ?_
        change ε / 2 ≤ |x - ∫ y, y ∂agePosterior tk a b (nk i) (nj i)|
        linarith [abs_sub_le x (∫ y, y ∂agePosterior tk a b (nk i) (nj i)) (f * tk)]
    _ ≤ _ := meas_ge_le_variance_div_sq (memLp_id_agePosterior ha hb (hle i) tk 2)
        (by positivity)

/-! ### Three lesions in linear order -/

/-- The conditional posterior kernel of `t_j` given `t_k`: `t ↦ agePosterior t a b n_k n_j`, the
law of `t r` for `r` with the posterior law `ratioPosterior a b n_k n_j`. -/
noncomputable def ageKernel (a b : ℝ) (nk nj : ℕ) : Kernel ℝ ℝ :=
  Kernel.map (Kernel.prod Kernel.id (Kernel.const ℝ (ratioPosterior a b nk nj)))
    fun p => p.1 * p.2

/-- The kernel `ageKernel a b n_k n_j` sends `t` to `agePosterior t a b n_k n_j`. -/
theorem ageKernel_apply (a b : ℝ) (nk nj : ℕ) (t : ℝ) :
    ageKernel a b nk nj t = agePosterior t a b nk nj := by
  rw [ageKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

/-- The marginal posterior law of the birth age `t_j` for three lesions `j → k → l` in linear order,
where the founder cell of `l` carries `n_l` somatic mutations, of which `n_k` are also present in
`k` and, among those, `n_j` also in `j` (`n_j ≤ n_k ≤ n_l`): the posterior law
`agePosterior t_l a₂ b₂ n_l n_k` of `t_k`, computed from lesions `k` and `l` with prior
`Beta(a₂, b₂)` on `t_k / t_l`, integrated against the conditional posterior
`agePosterior t_k a₁ b₁ n_k n_j` of `t_j` given `t_k` (prior `Beta(a₁, b₁)` on `t_j / t_k`). -/
noncomputable def chainAgePosterior (tl a₁ b₁ a₂ b₂ : ℝ) (nj nk nl : ℕ) : Measure ℝ :=
  (agePosterior tl a₂ b₂ nl nk).bind (ageKernel a₁ b₁ nk nj)

/-- The three-lesion marginal posterior of `t_j` integrates the conditional posterior: for
measurable `s`, `P(t_j ∈ s) = ∫ P(t_j ∈ s | t_k) dP(t_k)`. -/
theorem chainAgePosterior_apply (tl a₁ b₁ a₂ b₂ : ℝ) (nj nk nl : ℕ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    chainAgePosterior tl a₁ b₁ a₂ b₂ nj nk nl s =
      ∫⁻ t, agePosterior t a₁ b₁ nk nj s ∂agePosterior tl a₂ b₂ nl nk := by
  rw [chainAgePosterior, Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
  simp_rw [ageKernel_apply]

/-- The three-lesion marginal posterior of `t_j` is the law of `t_k r`, for `t_k` with the
posterior law `agePosterior t_l a₂ b₂ n_l n_k` and an independent `r` with the posterior law
`ratioPosterior a₁ b₁ n_k n_j`. -/
theorem chainAgePosterior_eq_map_prod (tl a₁ b₁ a₂ b₂ : ℝ) (nj nk nl : ℕ) :
    chainAgePosterior tl a₁ b₁ a₂ b₂ nj nk nl =
      ((agePosterior tl a₂ b₂ nl nk).prod (ratioPosterior a₁ b₁ nk nj)).map
        fun p => p.1 * p.2 := by
  ext s hs
  rw [chainAgePosterior_apply _ _ _ _ _ _ _ _ hs, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply ((show Measurable fun p : ℝ × ℝ => p.1 * p.2 by fun_prop) hs)]
  refine lintegral_congr fun t => ?_
  rw [agePosterior, Measure.map_apply (by fun_prop) hs]
  rfl

/-- For `a₁, b₁, a₂, b₂ > 0`, `n_j ≤ n_k ≤ n_l` and every real `t_l`, the three-lesion marginal
posterior of `t_j` is a probability measure. -/
theorem isProbabilityMeasure_chainAgePosterior {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) {nj nk nl : ℕ} (hjk : nj ≤ nk) (hkl : nk ≤ nl) (tl : ℝ) :
    IsProbabilityMeasure (chainAgePosterior tl a₁ b₁ a₂ b₂ nj nk nl) := by
  have hnj : (nj : ℝ) ≤ nk := Nat.cast_le.mpr hjk
  have := isProbabilityMeasure_agePosterior ha₂ hb₂ hkl tl
  have : IsProbabilityMeasure (ratioPosterior a₁ b₁ nk nj) := by
    rw [ratioPosterior_eq ha₁ hb₁ hjk]
    exact isProbabilityMeasureBeta (by positivity) (by linarith)
  rw [chainAgePosterior_eq_map_prod]
  infer_instance

/-- **Three-lesion posterior mean of the ancestor's birth age.** For `a₁, b₁, a₂, b₂ > 0`, every
real `t_l` and counts `n_j ≤ n_k ≤ n_l` (the founder cell of `l` carries `n_l` somatic mutations,
of which `n_k` are also in `k` and, among those, `n_j` also in `j`), the three-lesion marginal
posterior mean of `t_j` is
`t_l · (a₁ + n_j) / (a₁ + b₁ + n_k) · (a₂ + n_k) / (a₂ + b₂ + n_l)`.

Source: Labidi-Galy et al. (2017), Methods, “Estimating an evolutionary timeline”. -/
theorem integral_chainAgePosterior {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) {nj nk nl : ℕ} (hjk : nj ≤ nk) (hkl : nk ≤ nl) (tl : ℝ) :
    ∫ x, x ∂chainAgePosterior tl a₁ b₁ a₂ b₂ nj nk nl =
      tl * ((a₁ + nj) / (a₁ + b₁ + nk)) * ((a₂ + nk) / (a₂ + b₂ + nl)) := by
  rw [chainAgePosterior_eq_map_prod, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_prod_mul (f := fun x : ℝ => x) (g := fun y : ℝ => y),
    integral_agePosterior ha₂ hb₂ hkl, integral_ratioPosterior ha₁ hb₁ hjk]
  ring

/-- **Three-lesion law of total expectation.** For `a₁, b₁, a₂, b₂ > 0`, nested counts
`n_j ≤ n_k ≤ n_l` as in `chainAgePosterior` and every real `t_l`, the three-lesion marginal
posterior mean of `t_j` is the posterior mean over `t_k` of the conditional posterior mean
`E[t_j | t_k] = t_k (a₁ + n_j) / (a₁ + b₁ + n_k)`. -/
theorem integral_chainAgePosterior_eq_integral_integral {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁)
    (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) {nj nk nl : ℕ} (hjk : nj ≤ nk) (hkl : nk ≤ nl)
    (tl : ℝ) :
    ∫ x, x ∂chainAgePosterior tl a₁ b₁ a₂ b₂ nj nk nl =
      ∫ t, (∫ x, x ∂agePosterior t a₁ b₁ nk nj) ∂agePosterior tl a₂ b₂ nl nk := by
  simp_rw [integral_agePosterior ha₁ hb₁ hjk, mul_div_assoc]
  rw [integral_mul_const, integral_agePosterior ha₂ hb₂ hkl,
    integral_chainAgePosterior ha₁ hb₁ ha₂ hb₂ hjk hkl]
  ring

end Domains.Biology.CancerGenomics.BetaBinomialAncestorDating
