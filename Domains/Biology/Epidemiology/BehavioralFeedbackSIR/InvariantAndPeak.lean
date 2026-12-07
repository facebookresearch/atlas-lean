/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.BehavioralFeedbackSIR.Feedback
import Mathlib.Tactic.Linarith

/-!
# Invariant of motion and peak of the behavioral-feedback SIR model

This file collects, in one statement (`invariant_of_motion_and_peak`), the results of
M. Alutto, L. Cianfanelli, G. Como, F. Fagnani and F. Parise, *Behavioral-feedback SIR epidemic
model: analysis and control*, 2025 IEEE 64th Conference on Decision and Control (CDC), 3615–3621,
Section 2 (Lemma 1, Propositions 1–3, Lemma 2), Section 3 (Lemmas 4 and 5, and (20) of
Lemma 6) and Section 4 (the policy (33)–(34) and Proposition 4), for the model
`x' = -(b(x) / (1 + a y)) x y`, `y' = (b(x) / (1 + a y)) x y - γ y`, `z' = γ y`
with `γ > 0`, `a ≥ 0` and `b : [0, 1] → (0, ∞)` differentiable and non-decreasing.

The proofs are in `Basic.lean` (the invariant of motion and the basic dynamics of a solution),
`Peak.lean` (unimodality and the peak), `WellPosed.lean` (existence and uniqueness),
`Control.lean` (the regions below a capacity) and `Feedback.lean` (the feedback policy).

## Conventions

The policy follows the source's (33)–(34): `μ(x, y) = ρ(x, ȳ)` on `y = ȳ` while `x > x̄`, and
`μ = 0` elsewhere, in particular on `y = ȳ` for `x ≤ x̄`, where `ρ(x, ȳ) ≤ 0`
(`capacityFeedback`). A closed-loop solution has right derivatives at every `t ≥ 0`
(`IsControlledSolution`).
-/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.BehavioralFeedbackSIR

variable {b : ℝ → ℝ} {a γ : ℝ}

/-- **Invariant of motion and peak of the behavioral-feedback SIR model.** Let `γ > 0`,
`a ≥ 0`, and let `b : ℝ → ℝ` be positive, differentiable and non-decreasing on `[0, 1]`; write
`f(x) = x b(x)`, `R = reproductionNumber b a γ`, `ρ = rho b a γ`,
`g = integratingExponent b a γ`, `ψ = invariant b a γ`, `y_a = peakBound b a γ`,
`f⁻¹(γ (1 + a y)) = susceptibleAtThreshold b a γ y` and `φ = peakMap b a γ`. Then:

* `f` is strictly increasing on `[0, 1]`, and
  `(b(x) / (1 + a y)) x y - γ y = (R(x, y) - 1) γ y` for `y ≥ 0`.
* **Basic dynamics.** Every state `(x₀, y₀, z₀)` of the simplex has a solution
  (`IsSolution b a γ`) on `[0, ∞)`, and for every solution starting in the simplex: every
  solution with the same initial state agrees with it on `[0, ∞)`; it stays in the simplex;
  `x` is non-increasing; `y(t) > 0` for all `t ≥ 0` if and only if `y(0) > 0`; `x(t) → x∞`,
  `y(t) → 0` and `z(t) → 1 - x∞` for some `x∞`; if `y(0) > 0` and `R(x(0), y(0)) ≤ 1`, `y` is
  strictly decreasing on `[0, ∞)`; if `y(0) > 0` and `R(x(0), y(0)) > 1`, there is a peak time
  `t̂ > 0` with `y` strictly increasing on `[0, t̂]` and strictly decreasing on `[t̂, ∞)`; and if
  `y(0) = 0`, then `y(t) = 0` for all `t ≥ 0`.
* **Invariant of motion.** `ψ` is differentiable at every `(x, y)` with `0 < x < 1`, with
  derivative `(h, k) ↦ e^{-g(x)} ρ(x, y) h + e^{-g(x)} k`, so `ψ_x = e^{-g(x)} ρ(x, y)` and
  `ψ_y = e^{-g(x)}`; and `ψ(x(t), y(t)) = ψ(x(0), y(0))` for all `t ≥ 0` along every solution
  starting in the simplex with `x(0) > 0`.
* **Peak.** For every solution starting in the simplex with `y(0) > 0`: if `R(x(0), y(0)) ≤ 1`,
  then `y(t) ≤ y(0)` for all `t ≥ 0`. If `R(x(0), y(0)) > 1`, then for every `y ∈ (0, y_a]`
  there is exactly one `x ∈ [0, 1]` with `x b(x) = γ (1 + a y)`; `φ` is strictly increasing on
  `(0, y_a]`, with derivative `φ'(y) = e^{-g(f⁻¹(γ (1 + a y)))}` at every `y ∈ (0, y_a)`; and
  there is a time `t̂ > 0` with `y(t) ≤ y(t̂)` for all `t ≥ 0`, `y(t̂) ∈ (0, y_a]`,
  `φ(y(t̂)) = ψ(x(0), y(0))`, so `y(t̂) = φ⁻¹(ψ(x(0), y(0)))`
  (`Function.invFunOn φ (Ioc 0 y_a)`), and `x(t̂) b(x(t̂)) = γ (1 + a y(t̂))`.
* **Control.** Let `ȳ ∈ (0, 1)` with `R(1 - ȳ, ȳ) > 1` and `x̄ = f⁻¹(γ (1 + a ȳ))`. Then
  `x̄ ∈ (0, 1 - ȳ)`, `R(x̄, ȳ) = 1` and `φ(ȳ) = ψ(x̄, ȳ)`; for `x ≥ 0`, `y > 0`, `x + y ≤ 1`
  and `R(x, y) > 1`, `ψ(x, y) ≤ ψ(x̄, ȳ)` if and only if `φ⁻¹(ψ(x, y)) ≤ ȳ`. Every solution
  starting in the simplex at a state of `D⁻_ȳ` (`safeRegion b a γ ybar`) stays in `D⁻_ȳ` with
  `y ≤ ȳ`. Every solution starting in the simplex at a state of `D⁺_ȳ`
  (`unsafeRegion b a γ ybar`) exceeds `ȳ` at some time, and it first reaches `y = ȳ` at a time
  `t*` with `x(t*) = h(x(0), y(0))` (`susceptibleAtCapacity b a γ ybar`), where
  `h(x(0), y(0)) ∈ (x̄, 1 - ȳ]`. For the feedback policy `μ = capacityFeedback b a γ ybar`,
  which is `ρ(x, ȳ)` on `y = ȳ` for `x > x̄` and `0` elsewhere: from every state of `D_ȳ`
  (`capacityRegion ybar`) there is a closed-loop solution (`IsControlledSolution` with the
  control `u(t) = μ(x(t), y(t))`); and every closed-loop solution starting in `D_ȳ` stays in
  `D_ȳ`, with `u(t) ∈ [0, 1]` for all `t ≥ 0`. Starting in `D⁻_ȳ`, it has `u(t) = 0` for all
  `t ≥ 0`, so its cost `∫₀^∞ u` is `0`. Starting in `D⁺_ȳ`, it has times `t₁ < t₂` with
  `u = 0` on `[0, t₁)`, `y = ȳ` on `[t₁, t₂]`, `x(t₁) = h(x(0), y(0))`, `x(t₂) = x̄`,
  `u(t) = ρ(x(t), ȳ)` on `[t₁, t₂)` and `u = 0` on `[t₂, ∞)`; `u` is integrable on `[0, ∞)`
  and `∫₀^∞ u = (1 / (γ ȳ)) ∫_{x̄}^{h(x(0), y(0))} ρ(x, ȳ) dx`.

Source: M. Alutto, L. Cianfanelli, G. Como, F. Fagnani, F. Parise, *Behavioral-feedback SIR
epidemic model: analysis and control*, 2025 IEEE 64th Conference on Decision and Control (CDC),
3615–3621, Sections 2–4. -/
theorem invariant_of_motion_and_peak (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) :
    StrictMonoOn (fun x => x * b x) (Icc 0 1) ∧
    (∀ x y : ℝ, 0 ≤ y →
      b x / (1 + a * y) * x * y - γ * y = (reproductionNumber b a γ x y - 1) * γ * y) ∧
    -- Basic dynamics.
    (∀ x₀ y₀ z₀ : ℝ, 0 ≤ x₀ → 0 ≤ y₀ → 0 ≤ z₀ → x₀ + y₀ + z₀ = 1 →
      ∃ x y z : ℝ → ℝ, IsSolution b a γ x y z ∧ x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀) ∧
    (∀ x y z : ℝ → ℝ, IsSolution b a γ x y z → 0 ≤ y 0 → 0 ≤ z 0 → x 0 + y 0 + z 0 = 1 →
      (∀ x' y' z' : ℝ → ℝ, IsSolution b a γ x' y' z' → x' 0 = x 0 → y' 0 = y 0 →
        z' 0 = z 0 → ∀ t, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t) ∧
      (∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1) ∧
      AntitoneOn x (Ici 0) ∧
      ((∀ t, 0 ≤ t → 0 < y t) ↔ 0 < y 0) ∧
      (∃ xinf, Tendsto x atTop (𝓝 xinf) ∧ Tendsto y atTop (𝓝 0) ∧
        Tendsto z atTop (𝓝 (1 - xinf))) ∧
      (0 < y 0 → reproductionNumber b a γ (x 0) (y 0) ≤ 1 → StrictAntiOn y (Ici 0)) ∧
      (0 < y 0 → 1 < reproductionNumber b a γ (x 0) (y 0) →
        ∃ th, 0 < th ∧ StrictMonoOn y (Icc 0 th) ∧ StrictAntiOn y (Ici th)) ∧
      (y 0 = 0 → ∀ t, 0 ≤ t → y t = 0) ∧
      -- The invariant of motion.
      (0 < x 0 → ∀ t, 0 ≤ t → invariant b a γ (x t) (y t) = invariant b a γ (x 0) (y 0)) ∧
      -- The peak.
      (0 < y 0 → reproductionNumber b a γ (x 0) (y 0) ≤ 1 → ∀ t, 0 ≤ t → y t ≤ y 0) ∧
      (0 < y 0 → 1 < reproductionNumber b a γ (x 0) (y 0) →
        (∀ y' ∈ Ioc 0 (peakBound b a γ), ∃! x' ∈ Icc (0 : ℝ) 1, x' * b x' = γ * (1 + a * y')) ∧
        StrictMonoOn (peakMap b a γ) (Ioc 0 (peakBound b a γ)) ∧
        (∀ y' ∈ Ioo 0 (peakBound b a γ), HasDerivAt (peakMap b a γ)
          (exp (-integratingExponent b a γ (susceptibleAtThreshold b a γ y'))) y') ∧
        ∃ th, 0 < th ∧ (∀ t, 0 ≤ t → y t ≤ y th) ∧ y th ∈ Ioc 0 (peakBound b a γ) ∧
          peakMap b a γ (y th) = invariant b a γ (x 0) (y 0) ∧
          y th = Function.invFunOn (peakMap b a γ) (Ioc 0 (peakBound b a γ))
            (invariant b a γ (x 0) (y 0)) ∧
          x th * b (x th) = γ * (1 + a * y th))) ∧
    -- `ψ` is differentiable, with `ψ_x = e^{-g} ρ` and `ψ_y = e^{-g}`.
    (∀ x y : ℝ, x ∈ Ioo 0 1 → HasFDerivAt (fun p : ℝ × ℝ => invariant b a γ p.1 p.2)
      ((exp (-integratingExponent b a γ x) * rho b a γ x y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        exp (-integratingExponent b a γ x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)) ∧
    -- Control under a capacity `ȳ`.
    ∀ ybar, ybar ∈ Ioo (0 : ℝ) 1 → 1 < reproductionNumber b a γ (1 - ybar) ybar →
      susceptibleAtThreshold b a γ ybar ∈ Ioo 0 (1 - ybar) ∧
      reproductionNumber b a γ (susceptibleAtThreshold b a γ ybar) ybar = 1 ∧
      peakMap b a γ ybar = invariant b a γ (susceptibleAtThreshold b a γ ybar) ybar ∧
      (∀ x y : ℝ, 0 ≤ x → 0 < y → x + y ≤ 1 → 1 < reproductionNumber b a γ x y →
        (invariant b a γ x y ≤ invariant b a γ (susceptibleAtThreshold b a γ ybar) ybar ↔
          Function.invFunOn (peakMap b a γ) (Ioc 0 (peakBound b a γ))
            (invariant b a γ x y) ≤ ybar)) ∧
      (∀ x y z : ℝ → ℝ, IsSolution b a γ x y z → x 0 + y 0 + z 0 = 1 →
        (x 0, y 0) ∈ safeRegion b a γ ybar →
        ∀ t, 0 ≤ t → (x t, y t) ∈ safeRegion b a γ ybar ∧ y t ≤ ybar) ∧
      (∀ x y z : ℝ → ℝ, IsSolution b a γ x y z → x 0 + y 0 + z 0 = 1 →
        (x 0, y 0) ∈ unsafeRegion b a γ ybar →
        (∃ t, 0 ≤ t ∧ ybar < y t) ∧
        ∃ ts, 0 ≤ ts ∧ y ts = ybar ∧ (∀ t ∈ Ico 0 ts, y t < ybar) ∧
          x ts = susceptibleAtCapacity b a γ ybar (x 0) (y 0) ∧
          susceptibleAtCapacity b a γ ybar (x 0) (y 0) ∈
            Ioc (susceptibleAtThreshold b a γ ybar) (1 - ybar)) ∧
      (∀ x₀ y₀ : ℝ, (x₀, y₀) ∈ capacityRegion ybar → ∃ x y : ℝ → ℝ,
        IsControlledSolution b a γ (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y ∧
          x 0 = x₀ ∧ y 0 = y₀) ∧
      ∀ x y : ℝ → ℝ,
        IsControlledSolution b a γ (fun t => capacityFeedback b a γ ybar (x t) (y t)) x y →
        (x 0, y 0) ∈ capacityRegion ybar →
        (∀ t, 0 ≤ t → (x t, y t) ∈ capacityRegion ybar ∧
          capacityFeedback b a γ ybar (x t) (y t) ∈ Icc (0 : ℝ) 1) ∧
        ((x 0, y 0) ∈ safeRegion b a γ ybar →
          (∀ t, 0 ≤ t → capacityFeedback b a γ ybar (x t) (y t) = 0) ∧
          ∫ t in Ici 0, capacityFeedback b a γ ybar (x t) (y t) = 0) ∧
        ((x 0, y 0) ∈ unsafeRegion b a γ ybar →
          (∃ t₁ t₂, 0 ≤ t₁ ∧ t₁ < t₂ ∧
            (∀ t ∈ Ico 0 t₁, capacityFeedback b a γ ybar (x t) (y t) = 0) ∧
            (∀ t ∈ Icc t₁ t₂, y t = ybar) ∧
            x t₁ = susceptibleAtCapacity b a γ ybar (x 0) (y 0) ∧
            x t₂ = susceptibleAtThreshold b a γ ybar ∧
            (∀ t ∈ Ico t₁ t₂, capacityFeedback b a γ ybar (x t) (y t) = rho b a γ (x t) ybar) ∧
            ∀ t, t₂ ≤ t → capacityFeedback b a γ ybar (x t) (y t) = 0) ∧
          IntegrableOn (fun t => capacityFeedback b a γ ybar (x t) (y t)) (Ici 0) ∧
          ∫ t in Ici 0, capacityFeedback b a γ ybar (x t) (y t) =
            1 / (γ * ybar) * ∫ s in susceptibleAtThreshold b a γ ybar..susceptibleAtCapacity
              b a γ ybar (x 0) (y 0), rho b a γ s ybar) := by
  have hb := continuousOn_rate hb_diff
  refine ⟨strictMonoOn_mul_rate hb_pos hb_mono, fun x y hy => ?_, fun x₀ y₀ z₀ hx hy hz hs =>
    exists_isSolution ha hγ hb_pos hb_diff hb_mono hx hy hz hs, ?_,
    fun x y hx => hasFDerivAt_invariant hb_pos hb_diff hx y, ?_⟩
  · have : 0 < 1 + a * y := by positivity
    simp only [reproductionNumber]
    field_simp
  · intro x y z h hy0 hz0 hsum
    have hsum' : x 0 + y 0 ≤ 1 := by linarith
    refine ⟨fun x' y' z' h' hx hy hz t ht =>
        h.unique h' ha hγ hb_pos hb_diff hb_mono hy0 hsum' hx hy hz ht,
      fun t ht => h.mem_simplex hγ hb hy0 hz0 hsum ht,
      h.antitoneOn_susceptible ha hb_pos hb hy0,
      ⟨fun hpos => hpos 0 le_rfl, fun hpos t ht => h.infected_pos ha hb hpos ht⟩,
      h.tendsto_infectionFree ha hγ hb_pos hb hy0 hz0 hsum,
      fun hy0p hr => h.strictAntiOn_infected ha hγ hb_pos hb_diff hb_mono hy0p hsum' le_rfl hr,
      fun hy0p hr => ?_, fun hy0z t ht => h.infected_eq_zero ha hb hy0z ht,
      fun hx0 t ht => h.invariant_eq ha hb_pos hb_diff hy0 hx0 hsum' ht,
      fun hy0p hr t ht => h.le_peak_of_le_one ha hγ hb_pos hb_diff hb_mono hy0p hsum' hr ht,
      fun hy0p hr => ?_⟩
    · obtain ⟨th, hth, -, -, hinc, hdec⟩ :=
        h.exists_peak_time ha hγ hb_pos hb_diff hb_mono hy0p hz0 hsum hr
      exact ⟨th, hth, hinc, hdec⟩
    · obtain ⟨hb1, th, hth, hmax, hthB, hφ, hinv, hxth⟩ :=
        h.peak ha hγ hb_pos hb_diff hb_mono hy0p hz0 hsum hr
      refine ⟨fun y' hy' => ?_, strictMonoOn_peakMap ha hγ hb_pos hb_diff hb_mono hb1,
        fun y' hy' => hasDerivAt_peakMap ha hγ hb_pos hb_diff hb_mono hb1 hy',
        th, hth, hmax, hthB, hφ, hinv.symm, hxth⟩
      obtain ⟨hv, hv1⟩ := mul_rate_threshold_le ha hγ hb1 hy'
      obtain ⟨hm, he⟩ := susceptibleAtThreshold_spec (a := a) (γ := γ) hb_diff hv.le hv1
      exact ⟨_, ⟨hm, he⟩, fun x' hx' =>
        (strictMonoOn_mul_rate hb_pos hb_mono).injOn hx'.1 hm (hx'.2.trans he.symm)⟩
  · intro ybar hybar hR
    obtain ⟨-, -, hxbar, -, hRbar⟩ := threshold_spec ha hγ hb_pos hb_diff hb_mono hybar hR
    refine ⟨hxbar, hRbar, rfl, fun x y hx hy hxy hr => ?_, fun x y z h hsum h0 t ht =>
      h.mem_safeRegion ha hγ hb_pos hb_diff hb_mono hybar hR hsum h0 ht,
      fun x y z h hsum h0 => ⟨h.exists_capacity_lt ha hγ hb_pos hb_diff hb_mono hybar hR hsum h0,
        h.exists_first_hit ha hγ hb_pos hb_diff hb_mono hybar hR hsum h0⟩,
      fun x₀ y₀ h0 => exists_isControlledSolution ha hγ hb_pos hb_diff hb_mono hybar hR h0,
      fun x y h h0 => ?_⟩
    · obtain ⟨X, Y, Z, hsol, hX0, hY0, hZ0⟩ := exists_isSolution ha hγ hb_pos hb_diff hb_mono
        hx hy.le (by linarith : 0 ≤ 1 - x - y) (by ring)
      have := hsol.peak_le_iff ha hγ hb_pos hb_diff hb_mono hybar hR (hY0 ▸ hy)
        (by rw [hZ0]; linarith) (by rw [hX0, hY0, hZ0]; ring) (by rw [hX0, hY0]; exact hr)
      rwa [hX0, hY0] at this
    have hy0 : 0 ≤ y 0 := h0.2.1
    have hsum : x 0 + y 0 ≤ 1 := h0.2.2.1
    -- `h(x(0), y(0)) ∈ (x̄, 1 - ȳ]` from `D⁺_ȳ`, through the uncontrolled solution.
    have hcapmem : (x 0, y 0) ∈ unsafeRegion b a γ ybar →
        susceptibleAtCapacity b a γ ybar (x 0) (y 0) ∈
          Ioc (susceptibleAtThreshold b a γ ybar) (1 - ybar) := fun hu => by
      obtain ⟨X, Y, Z, hsol, hX0, hY0, hZ0⟩ := exists_isSolution ha hγ hb_pos hb_diff hb_mono
        h0.1 hy0 (by linarith : 0 ≤ 1 - x 0 - y 0) (by ring)
      have hu' : (X 0, Y 0) ∈ unsafeRegion b a γ ybar := by rw [hX0, hY0]; exact hu
      obtain ⟨-, -, -, -, -, hmem⟩ :=
        hsol.exists_first_hit ha hγ hb_pos hb_diff hb_mono hybar hR
          (by rw [hX0, hY0, hZ0]; ring) hu'
      rwa [hX0, hY0] at hmem
    have hγyb : 0 < γ * ybar := mul_pos hγ hybar.1
    refine ⟨fun t ht => ⟨?_, ?_⟩, fun hs => ⟨fun t ht =>
      (h.of_mem_safeRegion ha hγ hb_pos hb_diff hb_mono hybar hR hs ht).1, ?_⟩, fun hu => ?_⟩
    · obtain ⟨hx, hy, hxy⟩ := h.mem_simplex hγ hb_diff hybar hy0 hsum ht
      refine ⟨hx, hy, hxy, ?_⟩
      by_cases hs : (x 0, y 0) ∈ safeRegion b a γ ybar
      · exact (h.of_mem_safeRegion ha hγ hb_pos hb_diff hb_mono hybar hR hs ht).2.2
      · obtain ⟨s₁, -, h1, h2, -, h4⟩ :=
          h.of_mem_unsafeRegion ha hγ hb_pos hb_diff hb_mono hybar hR ⟨h0, hs⟩
        by_cases ht1 : t < s₁
        · exact (h1 t ⟨ht, ht1⟩).1.le
        by_cases ht2 : t ≤ s₁ + (susceptibleAtCapacity b a γ ybar (x 0) (y 0) -
            susceptibleAtThreshold b a γ ybar) / (γ * ybar)
        · exact (h2 t ⟨not_lt.1 ht1, ht2⟩).1.le
        · exact (h4 t (not_le.1 ht2).le).2
    · obtain ⟨h1, h2⟩ := capacityFeedback_mem ha hγ hb_pos hb_diff hb_mono hybar hR (y := y t)
        (h.mem_Icc ht)
      exact ⟨h1, h2.le⟩
    · rw [setIntegral_congr_fun measurableSet_Ici fun t ht =>
        (h.of_mem_safeRegion ha hγ hb_pos hb_diff hb_mono hybar hR hs ht).1]
      simp
    · obtain ⟨s₁, hs₁0, h1, h2, h3, h4⟩ :=
        h.of_mem_unsafeRegion ha hγ hb_pos hb_diff hb_mono hybar hR hu
      obtain ⟨hint, hJ⟩ := h.integral_of_mem_unsafeRegion ha hγ hb_pos hb_diff hb_mono hybar hR hu
      have hmem := hcapmem hu
      set L := (susceptibleAtCapacity b a γ ybar (x 0) (y 0) - susceptibleAtThreshold b a γ ybar) /
        (γ * ybar) with hLdef
      have hL : 0 < L := div_pos (sub_pos.2 hmem.1) hγyb
      have hγL : γ * ybar * L =
          susceptibleAtCapacity b a γ ybar (x 0) (y 0) - susceptibleAtThreshold b a γ ybar := by
        rw [hLdef]
        exact mul_div_cancel₀ _ hγyb.ne'
      refine ⟨⟨s₁, s₁ + L, hs₁0, by linarith, fun t ht => (h1 t ht).2, fun t ht => (h2 t ht).1,
        ?_, ?_, h3, fun t ht => (h4 t ht).1⟩, hint, hJ⟩
      · rw [(h2 s₁ ⟨le_rfl, by linarith⟩).2]
        ring
      · rw [(h2 (s₁ + L) ⟨by linarith, le_rfl⟩).2, add_sub_cancel_left, hγL]
        ring

end Domains.Biology.Epidemiology.BehavioralFeedbackSIR
