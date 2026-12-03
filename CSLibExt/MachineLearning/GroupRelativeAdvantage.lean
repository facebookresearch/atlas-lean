/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.FiniteProbability

/-!
# Group-relative advantage

Group relative policy optimization (GRPO) scores a response to a prompt by its reward,
standardized with the mean and the standard deviation of the rewards for that prompt. These are
computed either exactly, under a sampling policy, or from a finite group of sampled responses.

The prompts form a type `X` with no structure and the responses a measurable space `Y`. A sampling
policy is a family `α : X → Measure Y` of measures (in GRPO, of probability distributions
`α(· | x)`), and a reward is a function `r : X → Y → ℝ`. A Markov kernel `κ : Kernel X Y` is such a
family through its coercion `⇑κ`.

## Main definitions

* `populationAdvantage α r ε x y = (r x y - μ) / √(σ² + ε)`: the population group-relative
  advantage, with `μ = ∫ y', r x y' ∂α x` and `σ² = variance (r x) (α x)`, Mathlib's variance.
* `groupAdvantage r ε i = (r i - r̄) / √(s² + ε)`: its group estimate from the rewards
  `r : ι → ℝ` of a finite group, with the group mean `r̄ = sampleMean r` and the empirical
  variance `s² = sampleVar r` with divisor `G = card ι`, both from
  `MathlibExt.Probability.FiniteProbability`.

## Main statements

* `populationAdvantage_eq_div_sqrt_integral`: for an a.e.-measurable reward, Mathlib's variance in
  `populationAdvantage` is the integral `∫ (r x y' - μ)² ∂α x`.
* `groupAdvantage_eq_populationAdvantage_empirical`: the group estimate is the population advantage
  of the empirical distribution `(1 / G) ∑ j, δ_{y j}` of the responses, so `r̄` and `s²` are the
  plug-in counterparts of the population mean and variance.
* `sum_groupAdvantage`: the estimates of a group sum to `0`.
* `sampleVar_eq_zero_iff`, `groupAdvantage_eq_zero_of_sampleVar_eq_zero`: a group has empirical
  variance `0` exactly when its rewards are equal, and then every estimate is `0`.
* `groupAdvantage_zero_eq_standardize`: for `ε = 0` the estimate is the standardization
  `(r i - r̄) / s` of the rewards, with `x / 0 = 0` for a group of equal rewards.
* `sub_div_sqrt_sampleVarUnbiased_add_eq_mul_groupAdvantage`: for `s² + ε > 0`, with the divisor
  `G - 1` in the empirical variance, the estimate is multiplied by
  `√((s² + ε) / (G / (G - 1) * s² + ε))`, a factor that depends on `G`, `s` and `ε` only;
  `sub_div_sqrt_sampleVarUnbiased_eq_mul_groupAdvantage_zero` gives the factor `√((G - 1) / G)`
  for `ε = 0` and `s > 0`.
* `integral_populationAdvantage`, `integral_populationAdvantage_sq`: for an integrable reward under
  a probability measure the population advantage has mean `0`, and for an a.e.-measurable reward
  and `ε ≥ 0` its second moment is `σ² / (σ² + ε)`.

## References

* Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross
  and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and
  Off-Policy Training*, International Conference on Learning Representations (ICLR 2026),
  Sections 2 and 3.
* Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
  *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint,
  arXiv:2402.03300v3, Section 4.1.2.
* A. Fontana, M. Simoni, G. Rossolini, P. Mori and A. Saracino, *On the Hidden Objective Biases of
  Group-based Reinforcement Learning*, ACL 2026 (Volume 2: Short Papers), Section 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.FiniteProbability (sampleMean sampleVar sampleVarUnbiased standardize)

namespace Cslib.MachineLearning.GroupRelativeAdvantage

variable {X Y : Type*} [MeasurableSpace Y]

/-! ### The population advantage -/

-- The normalizer `σ_{α,r,ε}(x) = √(σ_{α,r}(x)² + ε)` of the population advantage, with
-- `σ_{α,r}(x)² = variance (r x) (α x)`.
noncomputable def normalizer (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ) (x : X) : ℝ :=
  √(variance (r x) (α x) + ε)

/-- **Population group-relative advantage.** For a family `α` of measures on the responses `Y`,
indexed by the prompts `x : X` (in GRPO, the distributions `α(· | x)` of a sampling policy), a
reward `r : X → Y → ℝ` and a constant `ε : ℝ`, the advantage of the response `y` to the prompt `x`
is `A_α(x, y) = (r(x, y) - μ_{α,r}(x)) / σ_{α,r,ε}(x)`, where `μ_{α,r}(x) = ∫ y', r x y' ∂α x` and
`σ_{α,r,ε}(x) = √(σ_{α,r}(x)² + ε)`. Here `σ_{α,r}(x)² = variance (r x) (α x)` is Mathlib's
variance: the Lebesgue integral of `(r(x, y') - μ_{α,r}(x))²` against `α x`, as a real number, so
`0` when that integral is infinite. The Bochner integral `μ_{α,r}(x)` is `0` when `r x` is not
integrable against `α x`, `√t = 0` for `t < 0`, and `t / 0 = 0`.

Source: Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil,
J. Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and
Off-Policy Training*, ICLR 2026, Section 3, equation (2), for probability distributions
`α(· | x)` and `0 < ε < 1`, and Section 2 for the on-policy case. -/
noncomputable def populationAdvantage (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ) (x : X)
    (y : Y) : ℝ :=
  (r x y - ∫ y', r x y' ∂α x) / normalizer α r ε x

lemma populationAdvantage_def (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ) (x : X) (y : Y) :
    populationAdvantage α r ε x y =
      (r x y - ∫ y', r x y' ∂α x) / √(variance (r x) (α x) + ε) :=
  rfl

-- For `r x` a.e.-measurable against `α x`, as for the measurable rewards of GRPO, Mathlib's
-- variance is the integral `∫ (r(x, y') - μ_{α,r}(x))² dα x (y')`.
theorem populationAdvantage_eq_div_sqrt_integral (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ)
    (x : X) (hr : AEMeasurable (r x) (α x)) (y : Y) :
    populationAdvantage α r ε x y =
      (r x y - ∫ y', r x y' ∂α x) / √(∫ y', (r x y' - ∫ y'', r x y'' ∂α x) ^ 2 ∂α x + ε) := by
  rw [populationAdvantage_def, variance_eq_integral hr]

-- Under a probability measure the population advantage has mean `0`.
theorem integral_populationAdvantage (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ) (x : X)
    [IsProbabilityMeasure (α x)] (hr : Integrable (r x) (α x)) :
    ∫ y, populationAdvantage α r ε x y ∂α x = 0 := by
  simp only [populationAdvantage]
  rw [integral_div, integral_sub hr (integrable_const _)]
  simp

-- For `ε ≥ 0` the second moment of the population advantage is `σ² / (σ² + ε)`.
theorem integral_populationAdvantage_sq (α : X → Measure Y) (r : X → Y → ℝ) {ε : ℝ} (x : X)
    (hr : AEMeasurable (r x) (α x)) (hε : 0 ≤ ε) :
    ∫ y, populationAdvantage α r ε x y ^ 2 ∂α x =
      variance (r x) (α x) / (variance (r x) (α x) + ε) := by
  simp only [populationAdvantage, normalizer, div_pow]
  rw [integral_div, ← variance_eq_integral hr,
    Real.sq_sqrt (add_nonneg (variance_nonneg _ _) hε)]

/-! ### The group estimate -/

/-- **Group estimate of the group-relative advantage.** For the rewards `r : ι → ℝ` of a finite
group of `G = card ι` responses and a constant `ε : ℝ`, the estimate for the response `i` is
`Â_i = (r_i - r̄) / √(s² + ε)`, where `r̄ = (1 / G) ∑_j r_j` is the group mean (`sampleMean r`)
and `s² = (1 / G) ∑_j (r_j - r̄)²` is the empirical variance with divisor `G` (`sampleVar r`);
`√t = 0` for `t < 0` and `t / 0 = 0`. In GRPO the rewards are `r_i = r(x, y_i)` for `G ≥ 2`
responses `y_1, …, y_G` to a prompt `x`, drawn independently from the sampling policy's
distribution `α(· | x)`.

Source: Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil,
J. Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and
Off-Policy Training*, ICLR 2026, Section 2, which forms the estimate from the empirical mean and
standard deviation of the group and `ε`; Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi,
H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical
Reasoning in Open Language Models*, arXiv:2402.03300v3, Section 4.1.2, which takes `ε = 0`.
Neither source fixes the divisor of the empirical variance. -/
noncomputable def groupAdvantage {ι : Type*} [Fintype ι] (r : ι → ℝ) (ε : ℝ) (i : ι) : ℝ :=
  (r i - sampleMean r) / √(sampleVar r + ε)

section Group

variable {ι : Type*} [Fintype ι]

-- Integrals against the empirical distribution `(1 / G) ∑ j, δ_{y j}` of a group of responses are
-- averages over the group.
private theorem integral_empirical {f : Y → ℝ} (hf : StronglyMeasurable f) (y : ι → Y) :
    ∫ z, f z ∂(∑ j, (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.dirac (y j)) =
      sampleMean fun j => f (y j) := by
  rw [integral_finsetSum_measure fun j _ =>
    have : Nonempty ι := ⟨j⟩
    (integrable_dirac' hf eNorm_lt_top).smul_measure (by simp)]
  simp only [integral_smul_measure, integral_dirac' _ _ hf, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Finset.sum_div]

-- The group estimate is the population advantage of the empirical distribution
-- `(1 / G) ∑ j, δ_{y j}` of the responses: the group mean and the empirical variance with
-- divisor `G` are the plug-in counterparts of the population mean and variance.
theorem groupAdvantage_eq_populationAdvantage_empirical (r : X → Y → ℝ) (ε : ℝ) (x : X)
    (hr : Measurable (r x)) (y : ι → Y) (i : ι) :
    groupAdvantage (fun j => r x (y j)) ε i =
      populationAdvantage (fun _ => ∑ j, (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.dirac (y j)) r ε x
        (y i) := by
  rw [populationAdvantage_def, variance_eq_integral hr.aemeasurable,
    integral_empirical hr.stronglyMeasurable,
    integral_empirical ((hr.sub_const _).pow_const 2).stronglyMeasurable]
  rfl

-- The estimates of a group sum to `0`, as the centred rewards `r i - r̄` do.
theorem sum_groupAdvantage (r : ι → ℝ) (ε : ℝ) : ∑ i, groupAdvantage r ε i = 0 := by
  simp only [groupAdvantage, ← Finset.sum_div,
    MathlibExt.Probability.FiniteProbability.sum_sub_sampleMean, zero_div]

-- In a group of empirical variance `0` every centred reward is `0`.
private theorem sub_sampleMean_eq_zero_of_sampleVar_eq_zero {r : ι → ℝ} (h : sampleVar r = 0)
    (i : ι) : r i - sampleMean r = 0 := by
  have : Nonempty ι := ⟨i⟩
  have hG : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [MathlibExt.Probability.FiniteProbability.sampleVar, div_eq_zero_iff, or_iff_left hG] at h
  exact pow_eq_zero_iff two_ne_zero |>.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (r j - sampleMean r)).mp h i
      (Finset.mem_univ i)

-- A group has empirical variance `0` exactly when its rewards are equal.
theorem sampleVar_eq_zero_iff {r : ι → ℝ} : sampleVar r = 0 ↔ ∀ i j, r i = r j := by
  constructor
  · intro h i j
    linarith [sub_sampleMean_eq_zero_of_sampleVar_eq_zero h i,
      sub_sampleMean_eq_zero_of_sampleVar_eq_zero h j]
  · intro h
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [MathlibExt.Probability.FiniteProbability.sampleVar]
    · obtain ⟨i₀⟩ := id hι
      have hG : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hmean : sampleMean r = r i₀ := by
        rw [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div,
          Finset.sum_congr rfl fun j _ => h j i₀, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_div_cancel_left₀ _ hG]
      simp [MathlibExt.Probability.FiniteProbability.sampleVar, hmean, h _ i₀]

-- In a group of empirical variance `0`, that is, of equal rewards, every estimate is `0`: for
-- `ε > 0` because the centred rewards vanish, and for `ε ≤ 0` also by `x / 0 = 0`.
theorem groupAdvantage_eq_zero_of_sampleVar_eq_zero {r : ι → ℝ} (h : sampleVar r = 0) (ε : ℝ)
    (i : ι) : groupAdvantage r ε i = 0 := by
  rw [groupAdvantage, sub_sampleMean_eq_zero_of_sampleVar_eq_zero h i, zero_div]

-- For `ε = 0` the estimate is the standardization `(r i - r̄) / s` of the rewards, `s` the
-- standard deviation with divisor `G`, as in the original GRPO.
theorem groupAdvantage_zero_eq_standardize (r : ι → ℝ) : groupAdvantage r 0 = standardize r := by
  funext i
  simp [groupAdvantage, standardize]

-- The empirical variance with divisor `G - 1` is `G / (G - 1)` times the one with divisor `G`.
private theorem sampleVarUnbiased_eq_mul_sampleVar (r : ι → ℝ) :
    sampleVarUnbiased r = Fintype.card ι / (Fintype.card ι - 1) * sampleVar r := by
  rw [MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div,
    MathlibExt.Probability.FiniteProbability.sampleVar]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hG | hG
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hG)
    simp
  · rw [div_mul_eq_mul_div]
    congr 1
    field_simp

-- With the divisor `G - 1` in the empirical variance, the estimate is multiplied by the factor
-- `√((s² + ε) / (G / (G - 1) * s² + ε))`, which depends on `G`, `s` and `ε` only.
theorem sub_div_sqrt_sampleVarUnbiased_add_eq_mul_groupAdvantage (r : ι → ℝ) {ε : ℝ}
    (hε : 0 < sampleVar r + ε) (i : ι) :
    (r i - sampleMean r) / √(sampleVarUnbiased r + ε) =
      √((sampleVar r + ε) / (Fintype.card ι / (Fintype.card ι - 1) * sampleVar r + ε)) *
        groupAdvantage r ε i := by
  rw [groupAdvantage, ← sampleVarUnbiased_eq_mul_sampleVar, Real.sqrt_div hε.le]
  have hs : √(sampleVar r + ε) ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  field_simp

-- For `ε = 0` and `s > 0`, the divisor `G - 1` multiplies the estimate by `√((G - 1) / G)`.
theorem sub_div_sqrt_sampleVarUnbiased_eq_mul_groupAdvantage_zero (r : ι → ℝ)
    (hs : 0 < sampleVar r) (i : ι) :
    (r i - sampleMean r) / √(sampleVarUnbiased r) =
      √((Fintype.card ι - 1) / Fintype.card ι) * groupAdvantage r 0 i := by
  have h := sub_div_sqrt_sampleVarUnbiased_add_eq_mul_groupAdvantage r (ε := 0)
    (by simpa using hs) i
  rw [add_zero, add_zero, add_zero] at h
  rw [h]
  congr 2
  have : Nonempty ι := ⟨i⟩
  have hG : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases eq_or_ne ((Fintype.card ι : ℝ) - 1) 0 with h1 | h1
  · rw [h1]
    simp
  · field_simp

end Group

end Cslib.MachineLearning.GroupRelativeAdvantage
