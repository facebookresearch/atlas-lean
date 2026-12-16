/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import MathlibExt.Probability.Causality.AugmentedIPW.Score
public import MathlibExt.Probability.Statistics.Sequential.EmpiricalBernstein

/-!
# Running average treatment effect under adaptive randomization

Units `i = 0, 1, 2, …` arrive one at a time. Unit `i` has fixed potential outcomes
`Y₀ i, Y₁ i ∈ [0, 1]` and is treated on the event `T i`, which is `ℱ (i + 1)`-measurable for a
filtration `ℱ`. Its propensity `P i` is `ℱ i`-measurable and equals the conditional expectation
`μ[1_{T i} | ℱ i]` of the assignment indicator almost surely, and takes values in
`[pmin, 1 - pmin]` almost surely for a known `pmin > 0`. Its outcome predictions `Ŷ₀ i, Ŷ₁ i` are
`ℱ i`-measurable with values in `[0, 1]` almost surely. The estimator of unit `i` is the AIPW
score `Causality.aipwScore` with the identity as covariate and the observed outcome
`Causality.observed (T i) (Y₀ i) (Y₁ i)`, that is

`Ŷ₁ i - Ŷ₀ i + 1_{T i} (Y₁ i - Ŷ₁ i) / P i - 1_{(T i)ᶜ} (Y₀ i - Ŷ₀ i) / (1 - P i)`:
the observed arm's residual, weighted by the inverse probability of that arm, with sign `+` for a
treated unit and `-` for a control unit.

## Main results

* `aipwScore_id_observed_sub`: the score minus the predicted contrast `Ŷ₁ - Ŷ₀` is that signed,
  inverse-probability-weighted residual of the observed arm.
* `abs_aipwScore_sub_le`: if the propensity lies in `[ε, 1 - ε]` with `ε > 0` and both outcome
  residuals are at most `1` in absolute value, the score is within `1 / ε` of the predicted
  contrast.
* `condExp_aipwScore_id_observed_sub`: given a sub-σ-algebra for which the propensity and the
  predictions are measurable, if the propensity is the conditional probability of treatment, the
  score minus the predicted contrast has conditional mean `(y₁ - ŷ₁) - (y₀ - ŷ₀)`.
* `runningATE_confidenceSequence`: the time-uniform confidence sequence for the running average
  treatment effect `t⁻¹ ∑_{i < t} (Y₁ i - Y₀ i)`, with radius `u(V_t) / t` where
  `V_t = ∑_{i < t} (X_i - (Ŷ₁ i - Ŷ₀ i))²`, at coverage at least `1 - 2α`, for a sub-exponential
  uniform boundary `u` with crossing probability `α` for scale `2 / pmin`
  (`IsSubExponentialBoundary`), from `empiricalBernstein_confidenceSequence`.

## References

* S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
  nonasymptotic confidence sequences*, [arXiv:1810.08240v9](https://arxiv.org/pdf/1810.08240v9).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics

open MeasureTheory Filter

section Residual

variable {Ω : Type*}

/-- **The AIPW score with fixed potential outcomes, centred at the predicted contrast.** Let
$T \subseteq \Omega$ be an assignment event, $e : \Omega \to \mathbb{R}$ a candidate propensity,
$\hat y_0, \hat y_1 : \Omega \to \mathbb{R}$ outcome predictions and $y_0, y_1 \in \mathbb{R}$
fixed potential outcomes, and let $\psi$ be the AIPW score with the
identity of $\Omega$ as covariate, propensity $e$, outcome regressions $\hat y_0, \hat y_1$ and
observed outcome $y_1$ on $T$ and $y_0$ off it. Then for every $\omega \in \Omega$,
the centered score $\psi(\omega)-(\hat y_1(\omega)-\hat y_0(\omega))$ equals
$(y_1-\hat y_1(\omega))/e(\omega)$ on $T$ and $-(y_0-\hat y_0(\omega))/(1-e(\omega))$ off $T$.

Lean sets $x / 0 = 0$, so a unit with $e(\omega) = 0$ (resp. $e(\omega) = 1$) has its treated
(resp. control) term equal to $0$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991,
[publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf),
§4.2, (4.3), p. 1070 (the propensity-weighted estimator, written there with
$(Z_t-P_t)/(P_t(1-P_t))$ for a $\{0,1\}$-valued $Z_t$); the source does not state this
rewriting separately. -/
theorem aipwScore_id_observed_sub (T : Set Ω) (e ŷ₀ ŷ₁ : Ω → ℝ) (y₀ y₁ : ℝ) (ω : Ω) :
    Causality.aipwScore T id (Causality.observed T (fun _ => y₀) (fun _ => y₁)) e ŷ₀ ŷ₁ ω -
        (ŷ₁ ω - ŷ₀ ω) =
      T.indicator (fun ω => (y₁ - ŷ₁ ω) / e ω) ω -
        Tᶜ.indicator (fun ω => (y₀ - ŷ₀ ω) / (1 - e ω)) ω := by
  rw [Causality.aipwScore_eq_of_consistency (T := T) (X := id) (Y₀ := fun _ => y₀)
    (Y₁ := fun _ => y₁) (e := e) (m₀ := ŷ₀) (m₁ := ŷ₁) (fun _ => rfl) ω]
  simp only [id_eq]
  ring

end Residual

section Bound

variable {Ω 𝒳 : Type*}

/-- **Bounded deviation of the AIPW score from the predicted contrast.** Let $\psi$ be the AIPW
score of an assignment event $T \subseteq \Omega$, a covariate
$X : \Omega \to \mathcal X$, an observed outcome $Y : \Omega \to \mathbb{R}$, a candidate
propensity $e : \mathcal X \to \mathbb{R}$ and candidate outcome regressions
$m_0, m_1 : \mathcal X \to \mathbb{R}$, and let $\varepsilon > 0$ and $\omega \in \Omega$. If
$\varepsilon \le e(X(\omega)) \le 1 - \varepsilon$, $|Y(\omega) - m_0(X(\omega))| \le 1$ and
$|Y(\omega) - m_1(X(\omega))| \le 1$, then

$$\bigl|\psi(\omega) - (m_1(X(\omega)) - m_0(X(\omega)))\bigr| \le \frac{1}{\varepsilon}.$$

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991,
[publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf),
§4.2, Corollary 2, p. 1070 (outcomes and predictions in $[0,1]$, propensities in
$[p_{\min},1-p_{\min}]$ and scale $2/p_{\min}$); the source does not state this bound separately. -/
theorem abs_aipwScore_sub_le {T : Set Ω} {X : Ω → 𝒳} {Y : Ω → ℝ} {e m₀ m₁ : 𝒳 → ℝ} {ε : ℝ}
    {ω : Ω} (hε : 0 < ε) (he : e (X ω) ∈ Set.Icc ε (1 - ε)) (h₀ : |Y ω - m₀ (X ω)| ≤ 1)
    (h₁ : |Y ω - m₁ (X ω)| ≤ 1) :
    |Causality.aipwScore T X Y e m₀ m₁ ω - (m₁ (X ω) - m₀ (X ω))| ≤ 1 / ε := by
  by_cases h : ω ∈ T
  · have hpos : 0 < e (X ω) := hε.trans_le he.1
    rw [Causality.aipwScore_of_mem h, add_sub_cancel_left, abs_div, abs_of_pos hpos]
    exact (div_le_div_of_nonneg_right h₁ hpos.le).trans
      (div_le_div_of_nonneg_left zero_le_one hε he.1)
  · have he' : ε ≤ 1 - e (X ω) := by linarith [he.2]
    have hpos : 0 < 1 - e (X ω) := hε.trans_le he'
    rw [Causality.aipwScore_of_notMem h, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hpos]
    exact (div_le_div_of_nonneg_right h₀ hpos.le).trans
      (div_le_div_of_nonneg_left zero_le_one hε he')

end Bound

section Measurability

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- **Measurability of the centered AIPW score.** On a measurable space $\Omega$, let $T$ be a
measurable assignment event, and let $e,\hat y_0,\hat y_1$ be measurable real functions.
For fixed potential outcomes $y_0,y_1$, let $X$ be the augmented inverse-probability-weighted
score using propensity $e$, predictions $\hat y_0,\hat y_1$, and the outcome of the assigned arm.
Then $X-(\hat y_1-\hat y_0)$ is measurable, with division by zero interpreted as zero.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991,
[publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf),
§4.2, (4.3), p. 1070 (the score); the source does not state this measurability lemma separately. -/
theorem measurable_aipwScore_id_observed_sub {T : Set Ω} (hT : MeasurableSet T)
    {e ŷ₀ ŷ₁ : Ω → ℝ} (he : Measurable e) (hŷ₀ : Measurable ŷ₀) (hŷ₁ : Measurable ŷ₁)
    (y₀ y₁ : ℝ) :
    Measurable fun ω => Causality.aipwScore T id
      (Causality.observed T (fun _ => y₀) (fun _ => y₁)) e ŷ₀ ŷ₁ ω - (ŷ₁ ω - ŷ₀ ω) := by
  simp_rw [aipwScore_id_observed_sub]
  exact (((measurable_const.sub hŷ₁).div he).indicator hT).sub
    (((measurable_const.sub hŷ₀).div (measurable_const.sub he)).indicator hT.compl)

end Measurability

section ConditionalMean

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}

/-- **Conditional mean of the AIPW score with a correct propensity.** Let $\mu$ be a finite
measure on $\Omega$, $\mathcal G$ a sub-σ-algebra, $T \subseteq \Omega$ a measurable assignment
event, and $e, \hat y_0, \hat y_1 : \Omega \to \mathbb{R}$ $\mathcal G$-measurable functions,
with $\hat y_0$, $\hat y_1$ integrable. Suppose $e = \mathbb E[\mathbf 1_T \mid \mathcal G]$
almost surely (the propensity is the conditional probability of treatment) and
$\varepsilon \le e \le 1 - \varepsilon$ almost surely for some $\varepsilon > 0$. Let
$y_0, y_1 \in \mathbb{R}$ be fixed potential outcomes and $\psi$ the AIPW score
with the identity of $\Omega$ as covariate, propensity $e$, outcome
regressions $\hat y_0, \hat y_1$ and observed outcome $y_1$ on $T$ and $y_0$ off it. Then,
almost surely,

$\mathbb E[\psi-(\hat y_1-\hat y_0)\mid\mathcal G]=(y_1-\hat y_1)-(y_0-\hat y_0)$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991,
[publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf),
§4.2, (4.3) and the following sentence, p. 1070 (the score is conditionally unbiased for
$Y_t(1)-Y_t(0)$ when $P_t=\mathbb E_{t-1}Z_t$); the source does not state this centered form. -/
theorem condExp_aipwScore_id_observed_sub [IsFiniteMeasure μ] (hm : m ≤ mΩ) {T : Set Ω}
    (hT : MeasurableSet[mΩ] T) {e ŷ₀ ŷ₁ : Ω → ℝ} (he : StronglyMeasurable[m] e)
    (hŷ₀ : StronglyMeasurable[m] ŷ₀) (hŷ₁ : StronglyMeasurable[m] ŷ₁)
    (hŷ₀i : Integrable ŷ₀ μ) (hŷ₁i : Integrable ŷ₁ μ)
    (hprop : e =ᵐ[μ] μ[T.indicator 1 | m]) {ε : ℝ} (hε : 0 < ε)
    (heε : ∀ᵐ ω ∂μ, e ω ∈ Set.Icc ε (1 - ε)) (y₀ y₁ : ℝ) :
    μ[fun ω => Causality.aipwScore T id (Causality.observed T (fun _ => y₀) (fun _ => y₁)) e ŷ₀
        ŷ₁ ω - (ŷ₁ ω - ŷ₀ ω) | m] =ᵐ[μ] fun ω => (y₁ - ŷ₁ ω) - (y₀ - ŷ₀ ω) := by
  classical
  -- The two arm residuals, each on its own arm.
  set g₁ : Ω → ℝ := T.indicator fun ω => y₁ - ŷ₁ ω with hg₁
  set g₀ : Ω → ℝ := Tᶜ.indicator fun ω => y₀ - ŷ₀ ω with hg₀
  have hform : (fun ω => Causality.aipwScore T id
      (Causality.observed T (fun _ => y₀) (fun _ => y₁)) e ŷ₀ ŷ₁ ω - (ŷ₁ ω - ŷ₀ ω)) =
      (fun ω => (e ω)⁻¹) * g₁ - (fun ω => (1 - e ω)⁻¹) * g₀ := by
    funext ω
    rw [aipwScore_id_observed_sub]
    by_cases h : ω ∈ T <;> simp [hg₁, hg₀, h, div_eq_inv_mul]
  have hZi : Integrable (T.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hT
  have hZci : Integrable (Tᶜ.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hT.compl
  have hg₁i : Integrable g₁ μ := ((integrable_const y₁).sub hŷ₁i).indicator hT
  have hg₀i : Integrable g₀ μ := ((integrable_const y₀).sub hŷ₀i).indicator hT.compl
  -- Pull the predictable residuals out of the arm indicators.
  have hg₁eq : g₁ = (fun ω => y₁ - ŷ₁ ω) * T.indicator 1 := by
    funext ω
    by_cases h : ω ∈ T <;> simp [hg₁, h]
  have hg₀eq : g₀ = (fun ω => y₀ - ŷ₀ ω) * Tᶜ.indicator 1 := by
    funext ω
    by_cases h : ω ∈ T <;> simp [hg₀, h]
  have hc₁ : μ[g₁ | m] =ᵐ[μ] (fun ω => y₁ - ŷ₁ ω) * μ[T.indicator 1 | m] := by
    rw [hg₁eq]
    exact condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.sub hŷ₁)
      (hg₁eq ▸ hg₁i) hZi
  have hc₀ : μ[g₀ | m] =ᵐ[μ] (fun ω => y₀ - ŷ₀ ω) * μ[Tᶜ.indicator 1 | m] := by
    rw [hg₀eq]
    exact condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.sub hŷ₀)
      (hg₀eq ▸ hg₀i) hZci
  -- The conditional probability of control.
  have hcompl : Tᶜ.indicator (1 : Ω → ℝ) = (fun _ => (1 : ℝ)) - T.indicator 1 := by
    funext ω
    by_cases h : ω ∈ T <;> simp [h]
  have hZc : μ[Tᶜ.indicator 1 | m] =ᵐ[μ] fun ω => 1 - e ω := by
    rw [hcompl]
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hZi m, hprop] with ω h₁ h₂
    rw [h₁, Pi.sub_apply, condExp_const hm, ← h₂]
  -- Pull out the inverse propensities, which are bounded by `ε⁻¹`.
  have hinv₁ : ∀ᵐ ω ∂μ, ‖(e ω)⁻¹‖ ≤ ε⁻¹ := by
    filter_upwards [heε] with ω hω
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hε.trans_le hω.1)]
    exact inv_anti₀ hε hω.1
  have hinv₀ : ∀ᵐ ω ∂μ, ‖(1 - e ω)⁻¹‖ ≤ ε⁻¹ := by
    filter_upwards [heε] with ω hω
    have h1 : ε ≤ 1 - e ω := by linarith [hω.2]
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hε.trans_le h1)]
    exact inv_anti₀ hε h1
  have hm₁ : StronglyMeasurable[m] fun ω => (e ω)⁻¹ := he.measurable.inv.stronglyMeasurable
  have hm₀ : StronglyMeasurable[m] fun ω => (1 - e ω)⁻¹ :=
    (measurable_const.sub he.measurable).inv.stronglyMeasurable
  have hi₁ : Integrable ((fun ω => (e ω)⁻¹) * g₁) μ :=
    hg₁i.bdd_mul (hm₁.mono hm).aestronglyMeasurable hinv₁
  have hi₀ : Integrable ((fun ω => (1 - e ω)⁻¹) * g₀) μ :=
    hg₀i.bdd_mul (hm₀.mono hm).aestronglyMeasurable hinv₀
  have hp₁ : μ[(fun ω => (e ω)⁻¹) * g₁ | m] =ᵐ[μ] (fun ω => (e ω)⁻¹) * μ[g₁ | m] :=
    condExp_stronglyMeasurable_mul_of_bound hm hm₁ hg₁i ε⁻¹ hinv₁
  have hp₀ : μ[(fun ω => (1 - e ω)⁻¹) * g₀ | m] =ᵐ[μ] (fun ω => (1 - e ω)⁻¹) * μ[g₀ | m] :=
    condExp_stronglyMeasurable_mul_of_bound hm hm₀ hg₀i ε⁻¹ hinv₀
  rw [hform]
  refine (condExp_sub hi₁ hi₀ m).trans ?_
  refine (hp₁.sub hp₀).trans ?_
  refine ((EventuallyEq.rfl.mul (hc₁.trans (EventuallyEq.rfl.mul hprop.symm))).sub
    (EventuallyEq.rfl.mul (hc₀.trans (EventuallyEq.rfl.mul hZc)))).trans ?_
  filter_upwards [heε] with ω hω
  have he0 : e ω ≠ 0 := (hε.trans_le hω.1).ne'
  have he1 : 1 - e ω ≠ 0 := (hε.trans_le (by linarith [hω.2])).ne'
  have k₁ : (e ω)⁻¹ * ((y₁ - ŷ₁ ω) * e ω) = y₁ - ŷ₁ ω := by
    rw [mul_comm (y₁ - ŷ₁ ω), ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
  have k₀ : (1 - e ω)⁻¹ * ((y₀ - ŷ₀ ω) * (1 - e ω)) = y₀ - ŷ₀ ω := by
    rw [mul_comm (y₀ - ŷ₀ ω), ← mul_assoc, inv_mul_cancel₀ he1, one_mul]
  simp only [Pi.sub_apply, Pi.mul_apply, k₁, k₀]

end ConditionalMean

section RunningATE

private lemma abs_sub_le_one_of_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : |x - y| ≤ 1 :=
  abs_sub_le_iff.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩

private lemma observed_const_mem_Icc {Ω : Type*} (T : Set Ω) {y₀ y₁ : ℝ}
    (h₀ : y₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    Causality.observed T (fun _ => y₀) (fun _ => y₁) ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ω ∈ T
  · simpa [Causality.observed, Set.indicator_apply, h] using h₁
  · simpa [Causality.observed, Set.indicator_apply, h] using h₀

/-- **Confidence sequence for the running average treatment effect under adaptive randomization.**
Let $(\Omega,\mu)$ be a probability space with a filtration $(\mathcal F_i)_{i\geq0}$. Let $u$
be a measurable sub-exponential uniform boundary of scale $2/p_{\min}$ and one-sided crossing
probability at most $\alpha$. Fix potential outcomes $y_i(0),y_i(1)\in[0,1]$. For round $i$,
the treatment event $T_i$ is observable at time $i+1$. The propensity $p_i$ and predictions
$h_i(0),h_i(1)$ are measurable at time $i$. Almost surely the predictions are in $[0,1]$,
$p_i=\mathbb E[\mathbf1_{T_i}\mid\mathcal F_i]$, and $p_{\min}\le p_i\le1-p_{\min}$
for a fixed $p_{\min}>0$. Write $H_i=h_i(1)-h_i(0)$. For a treated unit set
$R_i=(y_i(1)-h_i(1))/p_i$; for a control unit set $R_i=-(y_i(0)-h_i(0))/(1-p_i)$.
The observed score is $X_i=H_i+R_i$. Let $V_t=\sum_{i<t}R_i^2$, let $\bar X_t$ be the mean
of the first $t$ scores, and let $\tau_t=t^{-1}\sum_{i<t}(y_i(1)-y_i(0))$ be the running
average treatment effect. With probability at least $1-2\alpha$,
$|\bar X_t-\tau_t|<u(V_t)/t$ simultaneously at every positive integer time $t$.
The estimand is the running average of these units' fixed potential-outcome differences,
not a population mean. The measurable boundary has one-sided crossing level $\alpha$ on
this experiment's filtered probability space; the propensity is the actual assignment
probability, not an estimate substituted for it.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991,
[publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf),
§4.2, (4.3)–(4.4) and Corollary 2, p. 1070. -/
theorem runningATE_confidenceSequence {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m} {α : ℝ} {u : ℝ → ℝ}
    {T : ℕ → Set Ω} {P Ŷ₀ Ŷ₁ : ℕ → Ω → ℝ} {Y₀ Y₁ : ℕ → ℝ} {pmin : ℝ} (hpmin : 0 < pmin)
    (hT : ∀ i, MeasurableSet[ℱ (i + 1)] (T i)) (hP : ∀ i, StronglyMeasurable[ℱ i] (P i))
    (hPT : ∀ i, P i =ᵐ[μ] μ[(T i).indicator 1 | ℱ i])
    (hPb : ∀ i, ∀ᵐ ω ∂μ, P i ω ∈ Set.Icc pmin (1 - pmin))
    (hY₀ : ∀ i, Y₀ i ∈ Set.Icc (0 : ℝ) 1) (hY₁ : ∀ i, Y₁ i ∈ Set.Icc (0 : ℝ) 1)
    (hŶ₀ : ∀ i, StronglyMeasurable[ℱ i] (Ŷ₀ i)) (hŶ₁ : ∀ i, StronglyMeasurable[ℱ i] (Ŷ₁ i))
    (hŶ₀b : ∀ i, ∀ᵐ ω ∂μ, Ŷ₀ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hŶ₁b : ∀ i, ∀ᵐ ω ∂μ, Ŷ₁ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hu : IsSubExponentialBoundary μ ℱ (2 / pmin) α u) :
    1 - 2 * α ≤ μ.real {ω | ∀ t : ℕ, 0 < t →
      |(∑ i ∈ Finset.range t, Causality.aipwScore (T i) id
            (Causality.observed (T i) (fun _ => Y₀ i) (fun _ => Y₁ i)) (P i) (Ŷ₀ i) (Ŷ₁ i) ω) /
          (t : ℝ) - (∑ i ∈ Finset.range t, (Y₁ i - Y₀ i)) / (t : ℝ)| <
        u (∑ i ∈ Finset.range t, (Causality.aipwScore (T i) id
            (Causality.observed (T i) (fun _ => Y₀ i) (fun _ => Y₁ i)) (P i) (Ŷ₀ i) (Ŷ₁ i) ω -
              (Ŷ₁ i ω - Ŷ₀ i ω)) ^ 2) / (t : ℝ)} := by
  classical
  have hp : 0 < 1 / pmin := one_div_pos.2 hpmin
  have hab : -(1 / pmin) < 1 / pmin := by linarith
  have hscale : 1 / pmin - -(1 / pmin) = 2 / pmin := by ring
  have hu' : IsSubExponentialBoundary μ ℱ (1 / pmin - -(1 / pmin)) α u := by
    rw [hscale]; exact hu
  -- The centred scores `X i - (Ŷ₁ i - Ŷ₀ i)`, with the zero predictions.
  have hR : ∀ i, StronglyMeasurable[ℱ (i + 1)] fun ω => Causality.aipwScore (T i) id
      (Causality.observed (T i) (fun _ => Y₀ i) (fun _ => Y₁ i)) (P i) (Ŷ₀ i) (Ŷ₁ i) ω -
        (Ŷ₁ i ω - Ŷ₀ i ω) := fun i =>
    (measurable_aipwScore_id_observed_sub (m := ℱ (i + 1)) (hT i)
      ((hP i).mono (ℱ.mono (Nat.le_succ i))).measurable
      ((hŶ₀ i).mono (ℱ.mono (Nat.le_succ i))).measurable
      ((hŶ₁ i).mono (ℱ.mono (Nat.le_succ i))).measurable (Y₀ i) (Y₁ i)).stronglyMeasurable
  have hRb : ∀ i, ∀ᵐ ω ∂μ, Causality.aipwScore (T i) id
      (Causality.observed (T i) (fun _ => Y₀ i) (fun _ => Y₁ i)) (P i) (Ŷ₀ i) (Ŷ₁ i) ω -
        (Ŷ₁ i ω - Ŷ₀ i ω) ∈ Set.Icc (-(1 / pmin)) (1 / pmin) := by
    intro i
    filter_upwards [hPb i, hŶ₀b i, hŶ₁b i] with ω hpω h₀ h₁
    exact abs_le.1 (abs_aipwScore_sub_le (T := T i) (X := id)
      (Y := Causality.observed (T i) (fun _ => Y₀ i) (fun _ => Y₁ i)) (e := P i) (m₀ := Ŷ₀ i)
      (m₁ := Ŷ₁ i) hpmin hpω
      (abs_sub_le_one_of_mem_Icc (observed_const_mem_Icc (T i) (hY₀ i) (hY₁ i) ω) h₀)
      (abs_sub_le_one_of_mem_Icc (observed_const_mem_Icc (T i) (hY₀ i) (hY₁ i) ω) h₁))
  have h0 : ∀ _ : ℕ, ∀ᵐ _ ∂μ, (0 : ℝ) ∈ Set.Icc (-(1 / pmin)) (1 / pmin) :=
    fun _ => Eventually.of_forall fun _ => Set.mem_Icc.2 ⟨by linarith, hp.le⟩
  have key := empiricalBernstein_confidenceSequence (X := fun i ω => Causality.aipwScore (T i) id
      (Causality.observed (T i) (fun _ => Y₀ i) (fun _ => Y₁ i)) (P i) (Ŷ₀ i) (Ŷ₁ i) ω -
        (Ŷ₁ i ω - Ŷ₀ i ω)) (P := fun _ _ => 0) hab hR (fun _ => stronglyMeasurable_const) hRb
      h0 hu'
  -- The conditional means of the centred scores.
  have hce : ∀ i, μ[fun ω => Causality.aipwScore (T i) id
      (Causality.observed (T i) (fun _ => Y₀ i) (fun _ => Y₁ i)) (P i) (Ŷ₀ i) (Ŷ₁ i) ω -
        (Ŷ₁ i ω - Ŷ₀ i ω) | ℱ i] =ᵐ[μ] fun ω => (Y₁ i - Ŷ₁ i ω) - (Y₀ i - Ŷ₀ i ω) := fun i =>
    condExp_aipwScore_id_observed_sub (ℱ.le i) (ℱ.le (i + 1) _ (hT i)) (hP i) (hŶ₀ i) (hŶ₁ i)
      (Integrable.of_mem_Icc 0 1 ((hŶ₀ i).mono (ℱ.le i)).measurable.aemeasurable (hŶ₀b i))
      (Integrable.of_mem_Icc 0 1 ((hŶ₁ i).mono (ℱ.le i)).measurable.aemeasurable (hŶ₁b i))
      (hPT i) hpmin (hPb i) (Y₀ i) (Y₁ i)
  refine key.trans_eq (measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_))
  filter_upwards [ae_all_iff.2 hce] with ω hω
  simp only [hω, sub_zero]
  refine forall_congr' fun t => imp_congr_right fun _ => ?_
  rw [← sub_div, ← Finset.sum_sub_distrib]
  have hsum : ∀ x z y : ℝ, x = z → (|x / (t : ℝ)| < y ↔ |z / (t : ℝ)| < y) := by
    rintro x z y rfl
    exact Iff.rfl
  refine hsum _ _ _ (Finset.sum_congr rfl fun i _ => ?_)
  ring

end RunningATE

end MathlibExt.Probability.Statistics
