/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.SampleStandardize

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

* `groupAdvantage_eq_populationAdvantage_empirical`: for a measurable reward, the group estimate is
  the population advantage of the empirical distribution `(1 / G) ∑ j, δ_{y j}` of the responses,
  so `r̄` and `s²` are the plug-in counterparts of the population mean and variance.
* `groupAdvantage_zero_eq_standardize`: for `ε = 0` the estimate is the standardization
  `(r i - r̄) / s` of the rewards, with `x / 0 = 0` for a group of equal rewards.
* `sub_div_sqrt_sampleVarUnbiased_add_eq_mul_groupAdvantage`: for `s² + ε > 0`, with the divisor
  `G - 1` in the empirical variance, the estimate is multiplied by
  `√((s² + ε) / (G / (G - 1) * s² + ε))`, a factor that depends on `G`, `s` and `ε` only.
* `sampleZScore_eq_mul_groupAdvantage_zero`: for `ε = 0` the estimate with the divisor `G - 1` is
  the sample z-score `sampleZScore r i`, and it is `√((G - 1) / G)` times the estimate, for `s > 0`
  and, both sides being `0`, for `s = 0`; it rests on
  `MathlibExt.Probability.FiniteProbability.sampleZScore_eq_mul_standardize`.
* `sum_groupAdvantage`: the estimates of a group sum to `0`.

## Other statements

* `populationAdvantage_eq_div_sqrt_integral`: for an a.e.-measurable reward, Mathlib's variance in
  `populationAdvantage` is the Bochner integral `∫ (r x y' - μ)² ∂α x`, an identity of totalized
  values: both are `0` when that integrand is not integrable. For a probability measure and a
  square-integrable reward, both are the ordinary variance of the reward.
* `groupAdvantage_eq_zero_of_sampleVar_eq_zero`: in a group of empirical variance `0`, that is, of
  equal rewards (`MathlibExt.Probability.FiniteProbability.sampleVar_eq_zero_iff`), every
  estimate is `0`.
* `integral_populationAdvantage`, `integral_populationAdvantage_sq`: for an integrable reward under
  a probability measure the population advantage has mean `0`. For an a.e.-measurable reward and
  `ε ≥ 0`, the Bochner integral of its square is `σ² / (σ² + ε)`, an identity of totalized values:
  when `(r x y' - μ)²` is not integrable, as for a reward with finite mean and infinite variance,
  `σ²` is `0` and so is that integral, while for `ε > 0` the square of the advantage is not
  integrable either. For a probability measure and a square-integrable reward it is the ordinary
  second moment `σ² / (σ² + ε)`, with `0 / 0 = 0` when `σ² = ε = 0`.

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
open MathlibExt.Probability.FiniteProbability (sampleMean sampleVar sampleVarUnbiased standardize
  sampleZScore)

namespace Cslib.MachineLearning.GroupRelativeAdvantage

variable {X Y : Type*} [MeasurableSpace Y]

/-! ### The population advantage -/

-- The normalizer `σ_{α,r,ε}(x) = √(σ_{α,r}(x)² + ε)` of the population advantage, with
-- `σ_{α,r}(x)² = variance (r x) (α x)`.
noncomputable def normalizer (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ) (x : X) : ℝ :=
  √(variance (r x) (α x) + ε)

/-- **Population group-relative advantage.** Let $X$ be a set of prompts, $Y$ a measurable space of
responses, $(\alpha_x)_{x \in X}$ a family of measures on $Y$ (in group relative policy
optimization, the distributions $\alpha(\cdot \mid x)$ of a sampling policy), $r : X \times Y \to
\mathbb{R}$ a reward and $\varepsilon$ a real number. The population group-relative advantage of a
response $y$ to a prompt $x$ is

$$
A_\alpha(x, y) = \frac{r(x, y) - \mu_{\alpha,r}(x)}{\sigma_{\alpha,r,\varepsilon}(x)}, \qquad
  \mu_{\alpha,r}(x) = \int_Y r(x, y')\, d\alpha_x(y'), \quad
  \sigma_{\alpha,r,\varepsilon}(x) = \sqrt{\sigma_{\alpha,r}(x)^2 + \varepsilon},
$$

where $\sigma_{\alpha,r}(x)^2$ is the variance of $r(x, \cdot)$ under $\alpha_x$: the lower
Lebesgue integral of $(r(x, y') - \mu_{\alpha,r}(x))^2$ against $\alpha_x$, which is defined for
every function, measurable or not, converted to a real number, so $0$ when that integral is
infinite. The integral $\mu_{\alpha,r}(x)$ is the Bochner integral, $0$ when
$r(x, \cdot)$ is not integrable against $\alpha_x$; $\sqrt{t} = 0$ for $t < 0$, and $t / 0 = 0$.

In Lean the family is `α : X → Measure Y`, the reward `r : X → Y → ℝ`, the variance is Mathlib's
`variance (r x) (α x)` and $\sigma_{\alpha,r,\varepsilon}(x)$ is `normalizer α r ε x`.

Source: Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil,
J. Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and
Off-Policy Training*, ICLR 2026, Section 3, equation (2), for the distributions
$\alpha(\cdot \mid x)$ of a policy and $0 < \varepsilon < 1$, and Section 2 for the on-policy case;
the family here is any family of measures, the reward any real function and $\varepsilon$ any real
number. -/
noncomputable def populationAdvantage (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ) (x : X)
    (y : Y) : ℝ :=
  (r x y - ∫ y', r x y' ∂α x) / normalizer α r ε x

lemma populationAdvantage_def (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ) (x : X) (y : Y) :
    populationAdvantage α r ε x y =
      (r x y - ∫ y', r x y' ∂α x) / √(variance (r x) (α x) + ε) :=
  rfl

-- For `r x` a.e.-measurable against `α x`, as for the measurable rewards of GRPO, Mathlib's
-- variance is the Bochner integral `∫ (r(x, y') - μ_{α,r}(x))² dα x (y')`, an identity of
-- totalized values: both are `0` when that integrand is not integrable. For a probability measure
-- and a square-integrable reward, both are the ordinary variance of the reward.
theorem populationAdvantage_eq_div_sqrt_integral (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ)
    (x : X) (hr : AEMeasurable (r x) (α x)) (y : Y) :
    populationAdvantage α r ε x y =
      (r x y - ∫ y', r x y' ∂α x) / √(∫ y', (r x y' - ∫ y'', r x y'' ∂α x) ^ 2 ∂α x + ε) := by
  rw [populationAdvantage_def, variance_eq_integral hr]

-- For an integrable reward under a probability measure, the population advantage has mean `0`.
theorem integral_populationAdvantage (α : X → Measure Y) (r : X → Y → ℝ) (ε : ℝ) (x : X)
    [IsProbabilityMeasure (α x)] (hr : Integrable (r x) (α x)) :
    ∫ y, populationAdvantage α r ε x y ∂α x = 0 := by
  simp only [populationAdvantage]
  rw [integral_div, integral_sub hr (integrable_const _)]
  simp

-- For an a.e.-measurable reward and `ε ≥ 0`, the Bochner integral of the squared population
-- advantage is `σ² / (σ² + ε)`, an identity of totalized values: when `(r x y' - μ)²` is not
-- integrable, `σ²` is `0` and so is that integral, while for `ε > 0` its integrand is not
-- integrable either. For a probability measure and a square-integrable reward it is the ordinary
-- second moment, with `0 / 0 = 0` when `σ² = ε = 0`.
theorem integral_populationAdvantage_sq (α : X → Measure Y) (r : X → Y → ℝ) {ε : ℝ} (x : X)
    (hr : AEMeasurable (r x) (α x)) (hε : 0 ≤ ε) :
    ∫ y, populationAdvantage α r ε x y ^ 2 ∂α x =
      variance (r x) (α x) / (variance (r x) (α x) + ε) := by
  simp only [populationAdvantage, normalizer, div_pow]
  rw [integral_div, ← variance_eq_integral hr,
    Real.sq_sqrt (add_nonneg (variance_nonneg _ _) hε)]

/-! ### The group estimate -/

/-- **Group estimate of the group-relative advantage.** Let $\iota$ be a finite set of $G$ indices,
$(r_i)_{i \in \iota}$ real rewards and $\varepsilon$ a real number. The group estimate for the index
$i$ is

$$
\hat A_i = \frac{r_i - \bar r}{\sqrt{s^2 + \varepsilon}}, \qquad
  \bar r = \frac{1}{G} \sum_{j \in \iota} r_j, \quad
  s^2 = \frac{1}{G} \sum_{j \in \iota} (r_j - \bar r)^2,
$$

the group mean and the empirical variance with divisor $G$; $\sqrt{t} = 0$ for $t < 0$, $t / 0 = 0$,
and both are $0$ for an empty group. In group relative policy optimization the rewards are
$r_i = r(x, y_i)$ for $G \ge 2$ responses $y_1, \dots, y_G$ to a prompt $x$, drawn independently
from the distribution $\alpha(\cdot \mid x)$ of a sampling policy.

In Lean the rewards are `r : ι → ℝ`, the group mean is `sampleMean r` and the empirical variance
`sampleVar r`.

Source: Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil,
J. Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and
Off-Policy Training*, ICLR 2026, Section 2, which forms the estimate from the empirical mean and
standard deviation of the group and $\varepsilon$; Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi,
H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical
Reasoning in Open Language Models*, arXiv:2402.03300v3, Section 4.1.2, which divides by the
group standard deviation (the case $\varepsilon = 0$). Neither source fixes the divisor of the
empirical variance, which is $G$ here. -/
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

/-- **Group estimate as the population advantage of the empirical distribution.** Let `r` be a
reward `X → Y → ℝ` with `r x` measurable, `y : ι → Y` a finite group of `G = card ι` responses to
the prompt `x`, and `ε : ℝ`. The group estimate `Â_i` of the rewards `r(x, y_j)` is the population
advantage `A(x, y_i)` of the family that gives every prompt the empirical distribution
`(1 / G) ∑_j δ_{y_j}` of the responses: the group mean and the empirical variance with divisor `G`
are the integral and Mathlib's variance of the reward under that distribution.

Source: Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil,
J. Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and
Off-Policy Training*, ICLR 2026, Section 2, which estimates the advantage from a group with the
empirical mean and standard deviation of its rewards in place of the population ones; it fixes no
divisor and does not state this identity. -/
theorem groupAdvantage_eq_populationAdvantage_empirical (r : X → Y → ℝ) (ε : ℝ) (x : X)
    (hr : Measurable (r x)) (y : ι → Y) (i : ι) :
    groupAdvantage (fun j => r x (y j)) ε i =
      populationAdvantage (fun _ => ∑ j, (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.dirac (y j)) r ε x
        (y i) := by
  rw [populationAdvantage_def, variance_eq_integral hr.aemeasurable,
    integral_empirical hr.stronglyMeasurable,
    integral_empirical ((hr.sub_const _).pow_const 2).stronglyMeasurable]
  rfl

/-- **Group-relative advantage estimates sum to zero.** For the rewards `r : ι → ℝ` of a finite
group and any `ε : ℝ`, the group estimates sum to zero, `∑_i Â_i = 0`, as the centred rewards
`r_i - r̄` do.

Source: A. Fontana, M. Simoni, G. Rossolini, P. Mori and A. Saracino, *On the Hidden Objective
Biases of Group-based Reinforcement Learning*, ACL 2026 (Volume 2: Short Papers), Section 3, which
states that the centred rewards `r_i - r̄` of its equation (2) sum to zero. -/
theorem sum_groupAdvantage (r : ι → ℝ) (ε : ℝ) : ∑ i, groupAdvantage r ε i = 0 := by
  simp only [groupAdvantage, ← Finset.sum_div,
    MathlibExt.Probability.FiniteProbability.sum_sub_sampleMean, zero_div]

-- In a group of empirical variance `0`, that is, of equal rewards
-- (`MathlibExt.Probability.FiniteProbability.sampleVar_eq_zero_iff`), every estimate is `0`: for
-- `ε > 0` because the centred rewards vanish, and for `ε ≤ 0` also by `x / 0 = 0`.
theorem groupAdvantage_eq_zero_of_sampleVar_eq_zero {r : ι → ℝ} (h : sampleVar r = 0) (ε : ℝ)
    (i : ι) : groupAdvantage r ε i = 0 := by
  rw [groupAdvantage,
    MathlibExt.Probability.FiniteProbability.sub_sampleMean_eq_zero_of_sampleVar_eq_zero h i,
    zero_div]

/-- **Unregularized group estimate as the standardized reward.** For the rewards `r : ι → ℝ` of a
finite group, the group estimate for `ε = 0` is the standardization of the rewards,
`Â_i = (r_i - r̄) / s` (`standardize r i`), where `s = √(s²)` is the standard deviation with divisor
`G = card ι` and `t / 0 = 0` when `s = 0`.

Source: Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and
D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*,
arXiv:2402.03300v3, Section 4.1.2, which normalizes the rewards of a group by subtracting the group
average and dividing by the group standard deviation, without fixing its divisor. -/
theorem groupAdvantage_zero_eq_standardize (r : ι → ℝ) : groupAdvantage r 0 = standardize r := by
  funext i
  simp [groupAdvantage, standardize]

/-- **Group estimate with the divisor G - 1 as a rescaled estimate.** For the rewards `r : ι → ℝ`
of a finite group of `G = card ι` responses and `ε : ℝ` with `s² + ε > 0`, where `s²` is the
empirical variance with divisor `G`, using instead the empirical variance `s'²` with divisor
`G - 1` (`sampleVarUnbiased r`) multiplies every estimate by the same factor, which depends on `G`,
`s` and `ε` only: `(r_i - r̄) / √(s'² + ε) = √((s² + ε) / (G / (G - 1) * s² + ε)) * Â_i`, where
`G / (G - 1)` is `0` for `G = 1` by `t / 0 = 0`.

Source: Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil,
J. Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and
Off-Policy Training*, ICLR 2026, Section 2, and Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi,
H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical
Reasoning in Open Language Models*, arXiv:2402.03300v3, Section 4.1.2, form the estimate from the
standard deviation of the group without fixing its divisor; neither states this factor. -/
theorem sub_div_sqrt_sampleVarUnbiased_add_eq_mul_groupAdvantage (r : ι → ℝ) {ε : ℝ}
    (hε : 0 < sampleVar r + ε) (i : ι) :
    (r i - sampleMean r) / √(sampleVarUnbiased r + ε) =
      √((sampleVar r + ε) / (Fintype.card ι / (Fintype.card ι - 1) * sampleVar r + ε)) *
        groupAdvantage r ε i := by
  rw [groupAdvantage,
    ← MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_mul_sampleVar,
    Real.sqrt_div hε.le]
  have hs : √(sampleVar r + ε) ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  field_simp

/-- **Sample z-score as a rescaled unregularized group estimate.** For the rewards `r : ι → ℝ` of a
finite group of `G = card ι` responses, the estimate for `ε = 0` with the divisor `G - 1` is the
sample z-score `sampleZScore r i = (r_i - r̄) / s'`, with `s'` the standard deviation with divisor
`G - 1`, and it is `√((G - 1) / G)` times the estimate `Â_i` for `ε = 0`, with no hypothesis on the
group: when its empirical variance is `0`, a single response included, both sides are `0` by
`t / 0 = 0`.

Source: Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and
D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*,
arXiv:2402.03300v3, Section 4.1.2, which divides by the group standard deviation without fixing its
divisor; it does not state this factor. -/
theorem sampleZScore_eq_mul_groupAdvantage_zero (r : ι → ℝ) (i : ι) :
    sampleZScore r i = √((Fintype.card ι - 1) / Fintype.card ι) * groupAdvantage r 0 i := by
  rw [groupAdvantage_zero_eq_standardize,
    MathlibExt.Probability.FiniteProbability.sampleZScore_eq_mul_standardize]

end Group

end Cslib.MachineLearning.GroupRelativeAdvantage

namespace Cslib.MachineLearning

/-- In outcome supervision, every token receives the advantage of its response. -/
def outcomeTokenAdvantage {Y : Type*} (length : Y → ℕ) (y : Y) (advantage : ℝ)
    (_t : Fin (length y)) : ℝ := advantage

end Cslib.MachineLearning
