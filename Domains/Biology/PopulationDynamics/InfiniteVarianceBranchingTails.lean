/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.UnitRateExtinction
import Mathlib.Tactic.Positivity

/-!
# Extinction and spread for Lamperti branching

The time law is specified by conditioning on the first split, not by assigning the claimed
closed form to a survival function. For the spatial comparison the Brownian generator is
one half of the second derivative.
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability MathlibExt.Probability.BranchingTime
open Set Real Filter PowerBranching
open scoped ENNReal Topology

namespace PopulationDynamics.InfiniteVarianceBranching

/-- Parameters and generating function of Lamperti branching. The offspring measure $\nu$ has
unit mass in the probability model; $1<\gamma<2$, $C>0$, $\mu-1<C<\mu/\gamma$, and for
$0\le z\le1$ its generating function is $1-\mu(1-z)+C(1-z)^\gamma$.
The positive $C$ distinguishes the infinite-variance law from an affine PGF.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Model 2. -/
structure HasLampertiPGF (ν : Measure ℕ) (μ C γ : ℝ) : Prop where
  exponent : γ ∈ Ioo 1 2
  coefficient_pos : 0 < C
  coefficient_lower : μ - 1 < C
  coefficient_upper : C < μ / γ
  pgf_eq : EqOn (pgf id ν) (fun z => 1 - μ * (1 - z) + C * (1 - z) ^ γ) (Icc 0 1)

private theorem extinction_data {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {μ C γ : ℝ}
    (hν : HasLampertiPGF ν μ C γ) (hH : IsFirstSplitLaw ν H) :
    let S := fun t : ℝ => H.real (Ioi (.ofReal t))
    S 0 = 1 ∧ ∀ t ∈ Ici (0 : ℝ), 0 < S t ∧
      HasDerivWithinAt S (-(1 - μ) * S t - C * S t ^ (γ - 1 + 1)) (Ici 0) t := by
  have hγ : 0 ≤ γ := by linarith [hν.exponent.1]
  have ⟨h0, h⟩ := hH.survival_equation (by fun_prop (disch := positivity)) hν.pgf_eq
  refine ⟨h0, fun t ht => ⟨(h t ht).1, (h t ht).2.congr_deriv ?_⟩⟩
  simp only [sub_sub_cancel, sub_add_cancel]
  ring

/-- Suppose the offspring and extinction times have probability laws $\nu,H$ related by the
unit-rate first-split equation, with Lamperti PGF $1-\mu(1-z)+C(1-z)^\gamma$, $1<\gamma<2$,
$0<C$, $\mu-1<C<\mu/\gamma$. If $\mu\ne1$ and $t\ge0$, write $d=\gamma-1$ and $a=1-\mu$.
Then $H((t,\infty])=[e^{-dat}/(1+(C/a)(1-e^{-dat}))]^{1/d}$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(a,c). -/
theorem extinction_tail_noncritical {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {μ C γ t : ℝ}
    (hν : HasLampertiPGF ν μ C γ) (hH : IsFirstSplitLaw ν H) (hμ : μ ≠ 1) (ht : 0 ≤ t) :
    H.real (Ioi (.ofReal t)) = (exp (-(γ - 1) * (1 - μ) * t) /
      (1 + C / (1 - μ) * (1 - exp (-(γ - 1) * (1 - μ) * t)))) ^ (γ - 1)⁻¹ := by
  obtain ⟨h0, h⟩ := extinction_data hν hH
  exact noncritical_solution (sub_ne_zero.mpr hμ.symm) (sub_ne_zero.mpr hν.exponent.1.ne') h0
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) ht

/-- If the probability laws of offspring and extinction times obey the unit-rate first-split law
with Lamperti PGF $z+C(1-z)^\gamma$, $1<\gamma<2$ and $0<C<1/\gamma$, the probability of
survival to any $t\ge0$ is $(1+(\gamma-1)Ct)^{-1/(\gamma-1)}$, of Pareto index greater than one.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(b). -/
theorem extinction_tail_critical {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {C γ t : ℝ}
    (hν : HasLampertiPGF ν 1 C γ) (hH : IsFirstSplitLaw ν H) (ht : 0 ≤ t) :
    H.real (Ioi (.ofReal t)) = (1 + (γ - 1) * C * t) ^ (-(γ - 1)⁻¹) ∧ 1 < (γ - 1)⁻¹ := by
  obtain ⟨h0, h⟩ := extinction_data hν hH
  refine ⟨critical_solution (sub_ne_zero.mpr hν.exponent.1.ne') h0 (fun x hx => (h x hx).1)
    (fun x hx => by simpa using (h x hx).2) ht, ?_⟩
  rw [← one_div, lt_div_iff₀ (sub_pos.mpr hν.exponent.1)]
  linarith [hν.exponent.2]

private theorem exp_decay {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ => exp (-k * t)) atTop (𝓝 0) := by
  simpa [Function.comp_def, neg_mul] using
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)

/-- For probability laws $\nu,H$ satisfying the unit-rate first-split equation and Lamperti
PGF $1-\mu(1-z)+C(1-z)^\gamma$ with $1<\gamma<2$, $0<C$, $\mu-1<C<\mu/\gamma$ and
$\mu<1$, the survival tail multiplied by $e^{(1-\mu)t}$ converges to
$(1+C/(1-\mu))^{-1/(\gamma-1)}$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(a). -/
theorem extinction_subcritical_asymptotic {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {μ C γ : ℝ} (hν : HasLampertiPGF ν μ C γ)
    (hH : IsFirstSplitLaw ν H) (hμ : μ < 1) :
    Tendsto (fun t : ℝ => exp ((1 - μ) * t) * H.real (Ioi (.ofReal t))) atTop
      (𝓝 ((1 + C / (1 - μ)) ^ (-(γ - 1)⁻¹))) := by
  let a := 1 - μ
  let d := γ - 1
  have ha : 0 < a := sub_pos.mpr hμ
  have hd : 0 < d := sub_pos.mpr hν.exponent.1
  have he : Tendsto (fun t : ℝ => exp (-d * a * t)) atTop (𝓝 0) := by
    simpa only [neg_mul] using exp_decay (mul_pos hd ha)
  have hD : Tendsto (fun t : ℝ => 1 + C / a * (1 - exp (-d * a * t))) atTop
      (𝓝 (1 + C / a)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub he)) :
      Tendsto _ atTop (𝓝 ((1 : ℝ) + C / a * (1 - 0))))
  have hc := hν.coefficient_pos
  apply (hD.rpow_const (p := -d⁻¹) (Or.inl (by positivity))).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [extinction_tail_noncritical hν hH hμ.ne ht]
  change (1 + C / a * (1 - exp (-d * a * t))) ^ (-d⁻¹) = exp (a * t) * _
  have he1 : exp (-d * a * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_pos hd ha).le ht])
  have hden : 0 < 1 + C / a * (1 - exp (-d * a * t)) := by positivity
  change _ = exp (a * t) * (exp (-d * a * t) / _) ^ d⁻¹
  rw [Real.div_rpow (exp_pos _).le hden.le, ← exp_mul,
    show -d * a * t * d⁻¹ = -(a * t) by field_simp, exp_neg, Real.rpow_neg hden.le]
  field_simp [(exp_pos (a * t)).ne']

/-- For probability laws $\nu,H$ satisfying the unit-rate first-split equation with Lamperti
PGF $1-\mu(1-z)+C(1-z)^\gamma$, $1<\gamma<2$, $0<C$, $\mu-1<C<\mu/\gamma$ and $1<\mu$,
the survival probability tends to $((\mu-1)/C)^{1/(\gamma-1)}$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(c). -/
theorem extinction_supercritical_limit {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {μ C γ : ℝ} (hν : HasLampertiPGF ν μ C γ)
    (hH : IsFirstSplitLaw ν H) (hμ : 1 < μ) :
    Tendsto (fun t : ℝ => H.real (Ioi (.ofReal t))) atTop (𝓝 (((μ - 1) / C) ^ (γ - 1)⁻¹)) := by
  let b := μ - 1
  let d := γ - 1
  have hb : 0 < b := sub_pos.mpr hμ
  have hd : 0 < d := sub_pos.mpr hν.exponent.1
  have hc := hν.coefficient_pos
  have he := exp_decay (mul_pos hd hb)
  have hl : Tendsto (fun t : ℝ => (1 - C / b) * exp (-(d * b) * t) + C / b) atTop
      (𝓝 (C / b)) := by
    simpa using (tendsto_const_nhds.mul he |>.add tendsto_const_nhds :
      Tendsto _ atTop (𝓝 ((1 - C / b) * 0 + C / b)))
  have hr := (hl.inv₀ (div_pos hc hb).ne').rpow_const (p := d⁻¹) (Or.inr (inv_pos.mpr hd).le)
  rw [inv_div] at hr
  apply hr.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [extinction_tail_noncritical hν hH hμ.ne' ht]
  change ((1 - C / b) * exp (-(d * b) * t) + C / b)⁻¹ ^ d⁻¹ = _
  have ha : 1 - μ = -b := by dsimp [b]; ring
  rw [ha]
  change _ = (exp (-d * -b * t) / (1 + C / -b * (1 - exp (-d * -b * t)))) ^ d⁻¹
  congr 1
  rw [neg_mul_neg, ← inv_div]
  congr 1
  rw [show -(d * b) * t = -(d * b * t) by ring, exp_neg, div_neg]
  field_simp [(exp_pos (d * b * t)).ne'] <;> ring

/-- For any real $k,C$, the normalized inverse-square profile $p(x)=(1+kx)^{-2}$ satisfies
$p''(0)/2=C$ exactly when $3k^2=C$.

Sources: Derived here from Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3, equation (5).
The equivalence tests the origin equation; it does not identify a Brownian hitting probability. -/
theorem binary_profile_scale_iff (k C : ℝ) :
    (deriv (deriv (fun x : ℝ => (1 + k * x) ^ (-2 : ℝ))) 0 / 2 = C) ↔ 3 * k ^ 2 = C := by
  rw [second_deriv_affine_power (-2) k 0 (by simp)]
  norm_num
  ring_nf

end PopulationDynamics.InfiniteVarianceBranching
