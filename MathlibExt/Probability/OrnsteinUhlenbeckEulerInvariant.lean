/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OrnsteinUhlenbeckEulerTransient
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic

/-!
# Invariant law of the Euler approximation to Ornstein–Uhlenbeck motion

For a stable step, contraction of the argument of a characteristic function proves uniqueness
among *all* probability measures, not just Gaussian laws or laws with a finite variance.
At and beyond the stability threshold the finite-step formula instead gives a variance lower
bound linear in the number of steps.
-/

open MeasureTheory Finset Filter Asymptotics
open scoped Topology NNReal ProbabilityTheory

namespace ProbabilityTheory

/-- **One-step law of the centred Ornstein–Uhlenbeck Euler scheme.** For real $\theta,\sigma$
and $h\ge0$, push the Borel measure $\mu$ on $\mathbb R$ forward by $y\mapsto(1-\theta h)y$,
then convolve with $\mathcal N(0,\sigma^2h)$.

Source: Särkkä and Solin, *Applied Stochastic Differential Equations*,
[§3.4, (3.48), p. 39](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=47),
specialized to linear drift and constant diffusion. -/
@[expose] public noncomputable def ouEulerStepLaw (θ σ : ℝ) (h : ℝ≥0) (μ : Measure ℝ) : Measure ℝ :=
  (μ.map ((1 - θ * h) * ·)) ∗ gaussianReal 0 (σ ^ 2 * h).toNNReal

/-- **Euler update with an independent Brownian increment.** If $Y$ has law $\mu$ and is
independent of $W\sim\mathcal N(0,h)$, then the law of $(1-\theta h)Y+\sigma W$ is the
pushforward of $\mu$ by $y\mapsto(1-\theta h)y$ convolved with $\mathcal N(0,\sigma^2h)$.

Source: Särkkä and Solin, *Applied Stochastic Differential Equations*,
[§3.4, (3.48), p. 39](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=47),
for linear drift and constant diffusion. -/
public theorem hasLaw_ouEuler_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {Y W : Ω → ℝ} {h : ℝ≥0} (θ σ : ℝ)
    (hY : HasLaw Y μ P) (hW : HasLaw W (gaussianReal 0 h) P) (hi : IndepFun Y W P) :
    HasLaw (fun ω ↦ (1 - θ * h) * Y ω + σ * W ω) (ouEulerStepLaw θ σ h μ) P := by
  let a := 1 - θ * h
  have h₁ : HasLaw (fun ω ↦ a * Y ω) (μ.map (a * ·)) P :=
    HasLaw.comp ⟨(measurable_const_mul a).aemeasurable, rfl⟩ hY
  have h₂ : HasLaw (fun ω ↦ σ * W ω) (gaussianReal 0 (σ ^ 2 * h).toNNReal) P := by
    convert gaussianReal_const_mul hW σ using 2
    · ring
    · apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity)]
      rfl
  have hind := hi.comp (measurable_const_mul a) (measurable_const_mul σ)
  refine ⟨h₁.aemeasurable.add h₂.aemeasurable, ?_⟩
  exact (IndepFun.map_add_eq_map_conv_map₀ h₁.aemeasurable h₂.aemeasurable hind).trans
    (congrArg₂ Measure.conv h₁.map_eq h₂.map_eq)

private lemma invariant_unique {a : ℝ} (ha : |a| < 1) (η : Measure ℝ) [IsProbabilityMeasure η]
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : (μ.map (a * ·)) ∗ η = μ) (hν : (ν.map (a * ·)) ∗ η = ν) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  let d (s : ℝ) := ‖charFun μ s - charFun ν s‖
  have hstep (s : ℝ) : d s ≤ d (a * s) := by
    dsimp [d]
    nth_rw 1 [← hμ, ← hν]
    rw [charFun_conv, charFun_conv, charFun_map_mul, charFun_map_mul, ← sub_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)
  have hiter (n : ℕ) : d t ≤ d (a ^ n * t) := by
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ', mul_assoc] using ih.trans (hstep _)
  have h₀ : Tendsto (fun n : ℕ ↦ a ^ n * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).mul_const t
  have hd : Continuous d := (continuous_charFun.sub continuous_charFun).norm
  have hz : d 0 = 0 := by simp [d, charFun_zero]
  have hlim := (hd.tendsto 0).comp h₀
  rw [hz] at hlim
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (.of_forall hiter)) (norm_nonneg _)))

private lemma gaussian_fixed {θ σ : ℝ} {h : ℝ≥0} (hθ : 0 < θ) (hst : θ * h < 2) :
    let v := (σ ^ 2 / (θ * (2 - θ * h))).toNNReal
    ouEulerStepLaw θ σ h (gaussianReal 0 v) = gaussianReal 0 v := by
  intro v
  rw [ouEulerStepLaw, gaussianReal_map_const_mul, mul_zero,
    gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  apply NNReal.eq
  have hp := sub_pos.mpr hst
  change (1 - θ * (h : ℝ)) ^ 2 * (v : ℝ) + ((σ ^ 2 * (h : ℝ)).toNNReal : ℝ) = v
  have hv : (v : ℝ) = σ ^ 2 / (θ * (2 - θ * h)) :=
    Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (mul_pos hθ hp).le)
  rw [hv, Real.coe_toNNReal (σ ^ 2 * (h : ℝ)) (by positivity)]
  field_simp
  ring

/-- **Stable Euler invariant distribution and its variance bias.** Let $\theta,\sigma,h>0$ and
$a=1-\theta h$. The range $0<\theta h<2$ is equivalent to $|a|<1$. In this range the unique
invariant probability measure of the Euler scheme is $\mathcal N(0,v_h)$, with
$v_h=\sigma^2/[\theta(2-\theta h)]$. Its mean is zero, and its relative variance bias against
the exact stationary OU variance $v_\infty=\sigma^2/(2\theta)$ is
$(v_h-v_\infty)/v_\infty=\theta h/(2-\theta h)>0$.

Sources:
- Sargent and Stachurski, *A First Course in Quantitative Economics with Python*,
  [§§39.3–39.3.1, (39.4)–(39.5)](https://intro.quantecon.org/ar1_processes.html#stationarity-and-asymptotic-stability),
  for the unique invariant law of a stable Gaussian autoregression.
- Särkkä and Solin, *Applied Stochastic Differential Equations*,
  [Example 6.8, (6.73)–(6.75), p. 91](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=99),
  for the continuous stationary variance. The relative bias is derived here. -/
public theorem ouEuler_invariant_and_bias {θ σ : ℝ} {h : ℝ≥0} (hθ : 0 < θ) (hσ : 0 < σ)
    (hh : 0 < h) :
    let a := 1 - θ * h
    let v := σ ^ 2 / (θ * (2 - θ * h))
    let vExact := σ ^ 2 / (2 * θ)
    (0 < θ * h ∧ θ * h < 2 ↔ |a| < 1) ∧ (θ * h < 2 →
      0 < θ * (2 - θ * h) ∧
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], ouEulerStepLaw θ σ h μ = μ ↔
        μ = gaussianReal 0 v.toNNReal) ∧
      (∫ x, x ∂gaussianReal 0 v.toNNReal) = 0 ∧
      Var[id; gaussianReal 0 v.toNNReal] = v ∧
      (v - vExact) / vExact = θ * h / (2 - θ * h) ∧ 0 < (v - vExact) / vExact) := by
  intro a v vExact
  have hp : 0 < θ * (h : ℝ) := mul_pos hθ hh
  have hequiv : (0 < θ * (h : ℝ) ∧ θ * h < 2) ↔ |a| < 1 := by
    dsimp [a]; rw [abs_lt]; constructor <;> intro H <;> constructor <;> linarith [H.1, H.2]
  refine ⟨hequiv, fun hs ↦ ?_⟩
  have hd := mul_pos hθ (sub_pos.mpr hs)
  have hfix := gaussian_fixed (σ := σ) hθ hs
  have hv : 0 < v := div_pos (sq_pos_of_pos hσ) hd
  have hrel : (v - vExact) / vExact = θ * h / (2 - θ * h) := by
    dsimp [v, vExact]
    field_simp [hσ.ne', hθ.ne', (sub_pos.mpr hs).ne']
    ring
  refine ⟨hd, fun μ _ ↦ ⟨fun hμ ↦ invariant_unique (hequiv.mp ⟨hp, hs⟩) _ hμ hfix,
    fun he ↦ he ▸ hfix⟩, integral_id_gaussianReal, ?_, hrel, hrel ▸ div_pos hp (sub_pos.mpr hs)⟩
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ hv.le]

/-- **First-order invariant variance bias.** For $\theta,\sigma>0$, the Euler invariant
variance $v_h=\sigma^2/[\theta(2-\theta h)]$ has the expansion
$v_h=v_\infty(1+\theta h/2+O(h^2))$ as $h\downarrow0$, where $v_\infty=\sigma^2/(2\theta)$.

Sources:
- Sargent and Stachurski, *A First Course in Quantitative Economics with Python*,
  [§39.3, (39.4)–(39.5)](https://intro.quantecon.org/ar1_processes.html#stationarity-and-asymptotic-stability),
  for the discrete invariant variance.
- Särkkä and Solin, *Applied Stochastic Differential Equations*,
  [Example 6.8, p. 91](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=99), for the
  continuous invariant variance. The expansion here compares these formulas. -/
public theorem ouEuler_invariant_variance_expansion {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) :
    (fun h : ℝ ↦ (σ ^ 2 / (θ * (2 - θ * h))) / (σ ^ 2 / (2 * θ)) - (1 + θ * h / 2))
      =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ 2) := by
  apply IsBigO.of_bound (θ ^ 2)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hθ)] with h hh
  have hsmall : θ * h < 1 := by simpa [mul_comm] using (lt_div_iff₀ hθ).mp hh.2
  have hd : 0 < 2 - θ * h := by linarith
  have he : (σ ^ 2 / (θ * (2 - θ * h))) / (σ ^ 2 / (2 * θ)) - (1 + θ * h / 2) =
      θ ^ 2 * h ^ 2 / (2 * (2 - θ * h)) := by
    field_simp [hσ.ne', hθ.ne', hd.ne']
    ring
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ θ ^ 2 * h ^ 2 / (2 * (2 - θ * h))), abs_of_nonneg (sq_nonneg _)]
  apply div_le_self (by positivity)
  linarith

/-- **Variance divergence at and above the Euler stability threshold.** For $\theta,\sigma,h>0$
with $\theta h\ge2$ (equivalently $a=1-\theta h\le-1$), consider the Euler scheme started at a
deterministic $y$, driven by independent $\mathcal N(0,h)$ Brownian increments. At step $n$ its
variance is $\sigma^2h\sum_{j<n}a^{2j}\ge n\sigma^2h$, hence tends to infinity.

Source: Sargent and Stachurski, *A First Course in Quantitative Economics with Python*,
[§39.2.1–39.2.2, (39.2)–(39.3)](https://intro.quantecon.org/ar1_processes.html#moving-average-representation),
for the finite expansion of an autoregression. The threshold bound specializes that expansion. -/
public theorem ouEuler_unstable_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y ΔW : ℕ → Ω → ℝ} {θ σ y : ℝ} {h : ℝ≥0} (hθ : 0 < θ) (hσ : 0 < σ)
    (hu : 2 ≤ θ * h) (hY₀ : ∀ ω, Y 0 ω = y)
    (hY : ∀ k ω, Y (k + 1) ω = Y k ω - θ * h * Y k ω + σ * ΔW k ω)
    (hW : ∀ k, HasLaw (ΔW k) (gaussianReal 0 h) P) (hi : iIndepFun ΔW P) :
    let a := 1 - θ * h
    a ≤ -1 ∧ (∀ n : ℕ, Var[Y n; P] = σ ^ 2 * h * ∑ j ∈ range n, a ^ (2 * j) ∧
      n * (σ ^ 2 * h) ≤ Var[Y n; P]) ∧ Tendsto (fun n ↦ Var[Y n; P]) atTop atTop := by
  intro a
  have ha : a ≤ -1 := by dsimp [a]; linarith
  have hh : 0 < (h : ℝ) := by by_contra! H; nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.le H]
  have hnoise : 0 < σ ^ 2 * (h : ℝ) := mul_pos (sq_pos_of_pos hσ) hh
  have hmoment (n : ℕ) : Var[Y n; P] = σ ^ 2 * h * ∑ j ∈ range n, a ^ (2 * j) := by
    rw [(hasLaw_ouEuler hY₀ hY hW hi n).variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (mul_nonneg hnoise.le (sum_nonneg fun j _ ↦ by rw [pow_mul]; positivity))]
  have hbound (n : ℕ) : n * (σ ^ 2 * h) ≤ Var[Y n; P] := by
    have hb (j : ℕ) : 1 ≤ a ^ (2 * j) := by
      rw [pow_mul]
      exact one_le_pow₀ (by nlinarith [sq_nonneg (a + 1)])
    calc (n : ℝ) * (σ ^ 2 * h) = σ ^ 2 * h * ∑ _j ∈ range n, (1 : ℝ) := by simp [mul_comm]
      _ ≤ _ := (hmoment n) ▸ mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hb j) hnoise.le
  exact ⟨ha, fun n ↦ ⟨hmoment n, hbound n⟩, tendsto_atTop_mono hbound
    (tendsto_natCast_atTop_atTop.atTop_mul_const hnoise)⟩

end ProbabilityTheory
