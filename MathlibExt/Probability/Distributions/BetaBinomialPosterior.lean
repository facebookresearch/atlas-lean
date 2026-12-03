/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting

import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.Probability.Distributions.BetaMoments
import Mathlib.Tactic.FieldSimp

/-!
# Beta–binomial conjugacy

Let a success probability `R` have the prior law `Beta(α, β)` with `α, β > 0`, and given `R = r`
in `[0, 1]` let the number `K` of successes in `n` independent trials have the binomial law
`Bin(n, r)`, with mass `C(n, k) r ^ k (1 - r) ^ (n - k)`. The joint law of `(R, K)` on `ℝ × ℕ` is
`betaMeasure α β ⊗ₘ binomialKernel n`. The kernel `binomialKernel n` clamps its argument to
`[0, 1]`; this changes nothing almost surely, as `Beta(α, β)` is carried by `(0, 1)`. Write
`B(x, y) = Γ(x) Γ(y) / Γ(x + y)` for the beta function and `x⁽ᵐ⁾ = x (x + 1) ⋯ (x + m - 1)` for
the rising factorial (`ascPochhammer`). For every count `k` (with natural subtraction `n - k`):

* the joint law gives the event `{R ∈ A, K = k}` the mass
  `C(n, k) B(α + k, β + n - k) / B(α, β) · Beta(α + k, β + n - k)(A)`;
* the count `K` has the beta-binomial law (the prior predictive law, or evidence)
  `P(K = k) = C(n, k) α⁽ᵏ⁾ β⁽ⁿ⁻ᵏ⁾ / (α + β)⁽ⁿ⁾` (`betaBinomialPMF`);
* **conjugacy**: for `k ≤ n` the event `K = k` has positive probability, and the conditional law
  of `R` given `K = k` is `Beta(α + k, β + n - k)`.

Along the way: the density form of the update,
`x ^ k (1 - x) ^ m · Beta(α, β) = B(α + k, β + m) / B(α, β) · Beta(α + k, β + m)`, the ratio
`B(α + k, β + m) / B(α, β) = α⁽ᵏ⁾ β⁽ᵐ⁾ / (α + β)⁽ᵏ⁺ᵐ⁾`, and the variance
`α β / ((α + β) ^ 2 (α + β + 1))` of `Beta(α, β)`.

All statements about `betaMeasure` assume `α, β > 0`; outside that range it is not a probability
measure and no claim is made.

## Main results

* `ProbabilityTheory.binomialKernel`: the Markov kernel `r ↦ Bin(n, r)`, with `r` clamped to
  `[0, 1]`; `ProbabilityTheory.binomialKernel_apply_singleton`: its masses.
* `ProbabilityTheory.withDensity_pow_mul_one_sub_pow_betaMeasure`: the density form.
* `ProbabilityTheory.beta_add_nat_div_beta`: the beta ratio as rising factorials.
* `ProbabilityTheory.betaMeasure_compProd_binomialKernel_prod_singleton`: the joint masses.
* `ProbabilityTheory.snd_betaMeasure_compProd_binomialKernel_singleton`: the evidence.
* `ProbabilityTheory.map_fst_cond_betaMeasure_compProd_binomialKernel`: conjugacy.
* `ProbabilityTheory.memLp_id_betaMeasure`, `ProbabilityTheory.variance_id_betaMeasure`.

## References

* S. I. Labidi-Galy et al., *High grade serous ovarian carcinomas originate in the fallopian
  tube*, Nature Communications 8 (2017), 1093, Methods, “Estimating an evolutionary timeline”
  (a binomial count with a conjugate beta prior on its success probability, and the posterior
  `β(a + n_j, b + n_k − n_j)`). <https://doi.org/10.1038/s41467-017-00962-1>
* N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  2nd ed., Wiley (1995), ch. 25 (moments of the beta distribution).
* N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley
  (2005), ch. 6 (the beta-binomial distribution).
-/

@[expose] public section

open MeasureTheory Set Polynomial
open scoped ENNReal unitInterval

namespace ProbabilityTheory

/-- The binomial kernel: `r ↦ Bin(n, r)`, the law of the number of successes in `n` independent
trials of success probability `r`, with `r` clamped to `[0, 1]` (`Set.projIcc`), so that every
real `r` gives a probability measure. -/
noncomputable def binomialKernel (n : ℕ) : Kernel ℝ ℕ where
  toFun r := binomial n (projIcc 0 1 zero_le_one r)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    have h : Measurable fun r : ℝ => ((projIcc (0 : ℝ) 1 zero_le_one r : I) : ℝ) :=
      (continuous_subtype_val.comp continuous_projIcc).measurable
    convert Finset.measurable_sum (Finset.Iic n) (fun k _ => (ENNReal.measurable_ofReal.comp
      (((measurable_const (a := (n.choose k : ℝ))).mul (h.pow_const k)).mul
        (((measurable_const (a := (1 : ℝ))).sub h).pow_const (n - k)))).mul_const
          (Measure.dirac k s)) using 1
    funext r
    simp [binomial_eq_sum_dirac]

/-- For `r ∈ [0, 1]`, `binomialKernel n r` is the binomial law `Bin(n, r)`. -/
theorem binomialKernel_apply_of_mem (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    binomialKernel n r = binomial n ⟨r, hr⟩ := by
  change binomial n (projIcc 0 1 zero_le_one r) = _
  rw [projIcc_of_mem _ hr]

instance (n : ℕ) : IsMarkovKernel (binomialKernel n) :=
  ⟨fun _ => by change IsProbabilityMeasure (binomial n _); infer_instance⟩

/-- For `r ∈ [0, 1]` and every count `k`, `binomialKernel n r` gives `{k}` the binomial mass
`C(n, k) r ^ k (1 - r) ^ (n - k)` (zero for `k > n`). -/
theorem binomialKernel_apply_singleton (n k : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    binomialKernel n r {k} = ENNReal.ofReal (n.choose k * r ^ k * (1 - r) ^ (n - k)) := by
  rw [binomialKernel_apply_of_mem n hr, binomial_singleton]

/-- **Density form of the conjugate update.** For `α, β > 0` and natural `k, m`, weighting
`Beta(α, β)` by `x ^ k (1 - x) ^ m` gives `B(α + k, β + m) / B(α, β)` times
`Beta(α + k, β + m)`. -/
theorem withDensity_pow_mul_one_sub_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (k m : ℕ) :
    (betaMeasure α β).withDensity (fun x => ENNReal.ofReal (x ^ k * (1 - x) ^ m)) =
      ENNReal.ofReal (beta (α + k) (β + m) / beta α β) • betaMeasure (α + k) (β + m) := by
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (x ^ k * (1 - x) ^ m) := by fun_prop
  have hpdf : ∀ a b : ℝ, Measurable (betaPDF a b) := fun a b =>
    (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure, betaMeasure, ← withDensity_mul _ (hpdf α β) hf,
    ← withDensity_smul _ (hpdf _ _)]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, betaPDF]
  rw [← ENNReal.ofReal_mul (betaPDFReal_nonneg hα hβ x),
    ← ENNReal.ofReal_mul (div_nonneg (beta_pos (by positivity) (by positivity)).le
      (beta_pos hα hβ).le), betaPDFReal_mul_pow hα hβ]

/-- `B(α + k, β) = B(α, β) α⁽ᵏ⁾ / (α + β)⁽ᵏ⁾` for `α, β > 0`. -/
private lemma beta_add_nat_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    beta (α + k) β =
      beta α β * (ascPochhammer ℝ k).eval α / (ascPochhammer ℝ k).eval (α + β) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < α + k := by positivity
    rw [Nat.cast_succ, ← add_assoc, beta_add_one_left hk hβ, ih, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]
    have h1 := (ascPochhammer_pos k (α + β) (by positivity)).ne'
    have h2 : α + k + β ≠ 0 := by positivity
    have h3 : α + β + k ≠ 0 := by positivity
    field_simp
    ring

/-- `B(α, β + m) = B(α, β) β⁽ᵐ⁾ / (α + β)⁽ᵐ⁾` for `α, β > 0`. -/
private lemma beta_add_nat_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    beta α (β + m) =
      beta α β * (ascPochhammer ℝ m).eval β / (ascPochhammer ℝ m).eval (α + β) := by
  rw [beta_comm, beta_add_nat_left hβ hα, beta_comm, add_comm β α]

/-- **Beta ratio as rising factorials.** For `α, β > 0` and natural `k, m`,
`B(α + k, β + m) / B(α, β) = α⁽ᵏ⁾ β⁽ᵐ⁾ / (α + β)⁽ᵏ⁺ᵐ⁾`. -/
theorem beta_add_nat_div_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k m : ℕ) :
    beta (α + k) (β + m) / beta α β =
      (ascPochhammer ℝ k).eval α * (ascPochhammer ℝ m).eval β /
        (ascPochhammer ℝ (k + m)).eval (α + β) := by
  have hk : 0 < α + k := by positivity
  rw [beta_add_nat_right hk hβ, beta_add_nat_left hα hβ]
  have hmul : (ascPochhammer ℝ (k + m)).eval (α + β) =
      (ascPochhammer ℝ k).eval (α + β) * (ascPochhammer ℝ m).eval (α + β + k) := by
    rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]
  rw [hmul, show α + k + β = α + β + k by ring]
  have h0 := (beta_pos hα hβ).ne'
  have h1 := (ascPochhammer_pos k (α + β) (by positivity)).ne'
  have h2 := (ascPochhammer_pos m (α + β + k) (by positivity)).ne'
  field_simp

/-- **Joint masses of the beta-binomial model.** For `α, β > 0`, natural `n, k` and a measurable
`A ⊆ ℝ`, the joint law of `R ~ Beta(α, β)` and `K | R ~ Bin(n, R)` gives `{R ∈ A, K = k}` the
mass `C(n, k) B(α + k, β + (n - k)) / B(α, β) · Beta(α + k, β + (n - k))(A)`, with natural
subtraction `n - k` (both sides vanish for `k > n`, where `C(n, k) = 0`). -/
theorem betaMeasure_compProd_binomialKernel_prod_singleton {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (n k : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    (betaMeasure α β ⊗ₘ binomialKernel n) (A ×ˢ {k}) =
      ENNReal.ofReal (n.choose k * (beta (α + k) (β + (n - k : ℕ)) / beta α β)) *
        betaMeasure (α + k) (β + (n - k : ℕ)) A := by
  have := isProbabilityMeasureBeta hα hβ
  have hae : ∀ᵐ r ∂betaMeasure α β, binomialKernel n r {k} =
      ENNReal.ofReal (n.choose k) * ENNReal.ofReal (r ^ k * (1 - r) ^ (n - k)) := by
    filter_upwards [ae_mem_Ioo_betaMeasure α β] with r hr
    rw [binomialKernel_apply_singleton n k (Ioo_subset_Icc_self hr),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  rw [Measure.compProd_apply_prod hA (measurableSet_singleton k),
    lintegral_congr_ae (ae_restrict_of_ae hae), lintegral_const_mul _ (by fun_prop),
    ← withDensity_apply (fun x : ℝ => ENNReal.ofReal (x ^ k * (1 - x) ^ (n - k))) hA,
    withDensity_pow_mul_one_sub_pow_betaMeasure hα hβ, smul_apply, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- **Evidence of the beta-binomial model.** For `α, β > 0` and natural `n, k`, the number `K` of
successes, with `R ~ Beta(α, β)` and `K | R ~ Bin(n, R)`, has the beta-binomial law:
`P(K = k) = C(n, k) α⁽ᵏ⁾ β⁽ⁿ⁻ᵏ⁾ / (α + β)⁽ⁿ⁾` (`betaBinomialPMF n α β k`, zero for `k > n`). -/
theorem snd_betaMeasure_compProd_binomialKernel_singleton {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (n k : ℕ) :
    (betaMeasure α β ⊗ₘ binomialKernel n).snd {k} =
      ENNReal.ofReal (betaBinomialPMF n α β k) := by
  have := isProbabilityMeasureBeta (α := α + k) (β := β + (n - k : ℕ)) (by positivity)
    (by positivity)
  rw [Measure.snd_apply (measurableSet_singleton k), ← univ_prod,
    betaMeasure_compProd_binomialKernel_prod_singleton hα hβ n k MeasurableSet.univ,
    measure_univ, mul_one]
  congr 1
  by_cases hk : k ≤ n
  · rw [beta_add_nat_div_beta hα hβ, Nat.add_sub_cancel' hk, betaBinomialPMF]
    ring
  · simp [betaBinomialPMF, Nat.choose_eq_zero_of_lt (not_le.mp hk)]

/-- **Beta–binomial conjugacy.** For `α, β > 0` and natural `k ≤ n`, let `R ~ Beta(α, β)` and,
given `R`, `K ~ Bin(n, R)`. Then the conditional law of `R` given the event `K = k` (which has
positive probability) is `Beta(α + k, β + (n - k))`: the first marginal of the joint law
conditioned on `{K = k}` (`ProbabilityTheory.cond`) is `betaMeasure (α + k) (β + (n - k))`. -/
theorem map_fst_cond_betaMeasure_compProd_binomialKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n k : ℕ} (hk : k ≤ n) :
    ((betaMeasure α β ⊗ₘ binomialKernel n)[|Prod.snd ⁻¹' {k}]).map Prod.fst =
      betaMeasure (α + k) (β + (n - k : ℕ)) := by
  set c := ENNReal.ofReal (n.choose k * (beta (α + k) (β + (n - k : ℕ)) / beta α β)) with hc
  have hS : MeasurableSet (Prod.snd ⁻¹' {k} : Set (ℝ × ℕ)) :=
    measurable_snd (measurableSet_singleton k)
  have hmass : (betaMeasure α β ⊗ₘ binomialKernel n) (Prod.snd ⁻¹' {k}) = c := by
    have := isProbabilityMeasureBeta (α := α + k) (β := β + (n - k : ℕ)) (by positivity)
      (by positivity)
    rw [← univ_prod, betaMeasure_compProd_binomialKernel_prod_singleton hα hβ n k
      MeasurableSet.univ, measure_univ, mul_one]
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk))
    (div_pos (beta_pos (by positivity) (by positivity)) (beta_pos hα hβ)))).ne'
  ext A hA
  rw [Measure.map_apply measurable_fst hA, cond_apply hS, hmass, inter_comm, ← prod_eq,
    betaMeasure_compProd_binomialKernel_prod_singleton hα hβ n k hA, ← hc, ← mul_assoc,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

/-- For `α, β > 0` and every `p`, the identity is in `Lᵖ(Beta(α, β))`: the law is carried by
`(0, 1)`. -/
theorem memLp_id_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p : ℝ≥0∞) :
    MemLp id p (betaMeasure α β) := by
  have := isProbabilityMeasureBeta hα hβ
  refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Ioo_betaMeasure α β] with x hx
  rw [id, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- **Variance of the beta law.** For `α, β > 0`,
`Var[X] = α β / ((α + β) ^ 2 (α + β + 1))` for `X ~ Beta(α, β)`. -/
theorem variance_id_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  have := isProbabilityMeasureBeta hα hβ
  rw [variance_eq_sub (memLp_id_betaMeasure hα hβ 2)]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_sq_betaMeasure hα hβ, integral_id_betaMeasure hα hβ]
  have h1 : α + β ≠ 0 := by positivity
  have h2 : α + β + 1 ≠ 0 := by positivity
  field_simp
  ring

end ProbabilityTheory
