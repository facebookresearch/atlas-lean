/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.BehavioralFeedbackSIR.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The behavioral-feedback SIR model: unimodality and the peak of infection

For the behavioral-feedback SIR model of `Basic.lean` (M. Alutto, L. Cianfanelli, G. Como,
F. Fagnani and F. Parise, *Behavioral-feedback SIR epidemic model: analysis and control*, CDC 2025,
Section 2: Proposition 1, Lemma 2 and Proposition 3), this file proves that the infected
fraction of a solution with `y(0) > 0` is strictly decreasing when `R(x(0), y(0)) ≤ 1`, and
otherwise strictly increasing up to a peak time and strictly decreasing afterwards, and it
characterizes the peak through the invariant of motion.

## Main definitions

* `peakBound`: `y_a = 1` when `a = 0` and `y_a = min 1 ((f(1) - γ) / (a γ))` otherwise, where
  `f(x) = x b(x)`, so `f(1) = b(1)`.
* `susceptibleAtThreshold`: `f⁻¹(γ (1 + a y))`, as `Function.invFunOn` of `f` on `[0, 1]`.
* `peakMap`: `φ(y) = ψ(f⁻¹(γ (1 + a y)), y)`.

## Main results

* `strictMonoOn_mul_rate`: `f(x) = x b(x)` is strictly increasing on `[0, 1]`.
* `IsSolution.strictAntiOn_infected`, `IsSolution.exists_peak_time`: the unimodality of the
  infected fraction.
* `strictMonoOn_peakMap`: `φ` is strictly increasing on `(0, y_a]` when `f(1) > γ`.
* `hasDerivAt_peakMap`: `φ'(y) = e^{-g(f⁻¹(γ (1 + a y)))}` on `(0, y_a)` when `f(1) > γ`.
* `IsSolution.peak`: the peak value is `φ⁻¹(ψ(x(0), y(0)))` and lies on the curve `R = 1`.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.BehavioralFeedbackSIR

/-- **Upper end of the domain of the peak map of the behavioral-feedback SIR model.**
`y_a = 1` when `a = 0`, and `y_a = min 1 ((f(1) - γ) / (a γ))` when `a ≠ 0`, where
`f(x) = x b(x)`, so that `f(1) = b(1)`; `x / 0 = 0`. -/
noncomputable def peakBound (b : ℝ → ℝ) (a γ : ℝ) : ℝ :=
  if a = 0 then 1 else min 1 ((b 1 - γ) / (a * γ))

/-- **Susceptible fraction on the curve `R = 1` of the behavioral-feedback SIR model.**
`f⁻¹(γ (1 + a y))`, where `f(x) = x b(x)` on `[0, 1]`: the value of
`Function.invFunOn f (Icc 0 1)` at `γ (1 + a y)`, a point `x` of `[0, 1]` with
`x b(x) = γ (1 + a y)` whenever one exists (an unspecified real number otherwise). -/
noncomputable def susceptibleAtThreshold (b : ℝ → ℝ) (a γ y : ℝ) : ℝ :=
  Function.invFunOn (fun x => x * b x) (Icc 0 1) (γ * (1 + a * y))

/-- **Peak map of the behavioral-feedback SIR model.** `φ(y) = ψ(f⁻¹(γ (1 + a y)), y)`, where
`ψ = invariant b a γ` and `f⁻¹(γ (1 + a y)) = susceptibleAtThreshold b a γ y`. -/
noncomputable def peakMap (b : ℝ → ℝ) (a γ y : ℝ) : ℝ :=
  invariant b a γ (susceptibleAtThreshold b a γ y) y

variable {b : ℝ → ℝ} {a γ : ℝ}

/-! ### The map `f(x) = x b(x)` -/

theorem strictMonoOn_mul_rate (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) : StrictMonoOn (fun x => x * b x) (Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have h1 := hb_mono hx₁ hx₂ hlt.le
  have h2 := hb_pos x₁ hx₁
  have h3 : x₁ * b x₁ < x₂ * b x₁ := mul_lt_mul_of_pos_right hlt h2
  have h4 : x₂ * b x₁ ≤ x₂ * b x₂ := mul_le_mul_of_nonneg_left h1 hx₂.1
  exact h3.trans_le h4

theorem exists_mul_rate_eq (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {v : ℝ} (hv : 0 ≤ v)
    (hv1 : v ≤ b 1) : ∃ x ∈ Icc (0 : ℝ) 1, x * b x = v := by
  have hc : ContinuousOn (fun x => x * b x) (Icc 0 1) :=
    continuousOn_id.mul (continuousOn_rate hb_diff)
  have := intermediate_value_Icc zero_le_one hc
  simp only [zero_mul, one_mul] at this
  exact this ⟨hv, hv1⟩

theorem susceptibleAtThreshold_spec (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {y : ℝ}
    (hv : 0 ≤ γ * (1 + a * y)) (hv1 : γ * (1 + a * y) ≤ b 1) :
    susceptibleAtThreshold b a γ y ∈ Icc (0 : ℝ) 1 ∧
      susceptibleAtThreshold b a γ y * b (susceptibleAtThreshold b a γ y) =
        γ * (1 + a * y) := by
  have hex := exists_mul_rate_eq hb_diff hv hv1
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq (f := fun x => x * b x) hex⟩

theorem susceptibleAtThreshold_eq (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hb_mono : MonotoneOn b (Icc 0 1)) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hxy : x * b x = γ * (1 + a * y)) :
    susceptibleAtThreshold b a γ y = x := by
  have hv : 0 ≤ γ * (1 + a * y) := hxy ▸ mul_nonneg hx.1 (hb_pos x hx).le
  have hv1 : γ * (1 + a * y) ≤ b 1 := by
    rw [← hxy]
    have := (strictMonoOn_mul_rate hb_pos hb_mono).monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
    simpa using this
  obtain ⟨hmem, heq⟩ := susceptibleAtThreshold_spec hb_diff hv hv1
  exact (strictMonoOn_mul_rate hb_pos hb_mono).injOn hmem hx (heq.trans hxy.symm)

/-! ### Slopes -/

private theorem eventually_lt_of_hasDerivWithinAt_neg {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t) t) (hf' : f' < 0) : ∀ᶠ s in 𝓝[>] t, f s < f t := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1 (hf.mono Ioi_subset_Ici_self)
  rw [sdiff_singleton_eq_self (fun h => lt_irrefl t h)] at h
  filter_upwards [h.eventually (gt_mem_nhds hf'), self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field] at hs
  have hst' : 0 < s - t := sub_pos.2 hst
  have := (div_neg_iff.1 hs)
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · linarith
  · linarith

private theorem nonneg_of_hasDerivAt_of_eventually_lt {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t)
    (hl : ∀ᶠ s in 𝓝[<] t, f s < f t) : 0 ≤ f' := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono t fun s hs => (mem_Iio.1 hs).ne)
  refine ge_of_tendsto h ?_
  filter_upwards [hl, self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field]
  exact (div_pos_of_neg_of_neg (sub_neg.2 hs) (sub_neg.2 hst)).le

/-! ### The peak map -/

theorem continuousOn_invariant (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioc (0 : ℝ) 1) (y : ℝ) :
    ContinuousOn (fun x => invariant b a γ x y) (Icc x₀ 1) := by
  have hI := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_invariantIntegrand (a := a) (γ := γ) hb_pos hb_diff hx₀) left_mem_uIcc
  rw [uIcc_of_ge hx₀.2] at hI
  exact (continuousOn_const.mul
    (continuousOn_integratingExponent (a := a) (γ := γ) hb_pos hb_diff hx₀).neg.rexp).sub hI

theorem invariant_sub_invariant (x y₁ y₂ : ℝ) :
    invariant b a γ x y₂ - invariant b a γ x y₁ =
      (y₂ - y₁) * exp (-integratingExponent b a γ x) := by
  simp only [invariant]
  ring

-- For `γ > 0`, `a ≥ 0` and `γ < f(1)`, every `y ∈ (0, y_a]` has `0 < γ (1 + a y) ≤ f(1)`.
theorem mul_rate_threshold_le (ha : 0 ≤ a) (hγ : 0 < γ) (hb1 : γ < b 1) {y : ℝ}
    (hy : y ∈ Ioc 0 (peakBound b a γ)) : 0 < γ * (1 + a * y) ∧ γ * (1 + a * y) ≤ b 1 := by
  refine ⟨by have := hy.1; positivity, ?_⟩
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0
    simp only [zero_mul, add_zero, mul_one]
    exact hb1.le
  · have hy2 : y ≤ (b 1 - γ) / (a * γ) := by
      have := hy.2
      simp only [peakBound, ha0.ne', ite_false] at this
      exact this.trans (min_le_right _ _)
    rw [le_div_iff₀ (mul_pos ha0 hγ)] at hy2
    nlinarith

theorem strictMonoOn_peakMap (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb1 : γ < b 1) : StrictMonoOn (peakMap b a γ) (Ioc 0 (peakBound b a γ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨hv₁, hv₁'⟩ := mul_rate_threshold_le ha hγ hb1 hy₁
  obtain ⟨hv₂, hv₂'⟩ := mul_rate_threshold_le ha hγ hb1 hy₂
  obtain ⟨hm₁, he₁⟩ := susceptibleAtThreshold_spec hb_diff hv₁.le hv₁'
  obtain ⟨hm₂, he₂⟩ := susceptibleAtThreshold_spec hb_diff hv₂.le hv₂'
  set x₁ := susceptibleAtThreshold b a γ y₁
  set x₂ := susceptibleAtThreshold b a γ y₂
  have hf := strictMonoOn_mul_rate hb_pos hb_mono
  have hx₁pos : 0 < x₁ := lt_of_le_of_ne hm₁.1 fun he => by
    rw [← he] at he₁
    simp only [zero_mul] at he₁
    linarith
  have hx₁₂ : x₁ ≤ x₂ := by
    by_contra hc
    push Not at hc
    have := hf hm₂ hm₁ hc
    simp only at this
    rw [he₁, he₂] at this
    have h1 : a * y₁ ≤ a * y₂ := mul_le_mul_of_nonneg_left hlt.le ha
    have h2 : γ * (1 + a * y₁) ≤ γ * (1 + a * y₂) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    linarith
  have hpart : invariant b a γ x₁ y₁ ≤ invariant b a γ x₂ y₁ := by
    have hmono : MonotoneOn (fun x => invariant b a γ x y₁) (Icc x₁ x₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x₁ x₂)
        ((continuousOn_invariant hb_pos hb_diff ⟨hx₁pos, hm₁.2⟩ y₁).mono
          (Icc_subset_Icc le_rfl hm₂.2)) ?_ ?_
      · rw [interior_Icc]
        intro s hs
        exact (hasDerivAt_invariant_fst hb_pos hb_diff
          ⟨hx₁pos.trans hs.1, hs.2.trans_le hm₂.2⟩ y₁).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hx₁pos.trans hs.1, hs.2.trans_le hm₂.2⟩
        rw [(hasDerivAt_invariant_fst hb_pos hb_diff hsI y₁).deriv]
        refine mul_nonneg (exp_pos _).le ?_
        rw [rho_eq, sub_nonneg]
        have hfs : x₁ * b x₁ < s * b s := hf hm₁ (Ioo_subset_Icc_self hsI) hs.1
        have hspos : 0 < s * b s := mul_pos hsI.1 (hb_pos s (Ioo_subset_Icc_self hsI))
        rw [div_le_one hspos, ← he₁]
        exact hfs.le
    exact hmono (left_mem_Icc.2 hx₁₂) (right_mem_Icc.2 hx₁₂) hx₁₂
  have hpart2 := invariant_sub_invariant (b := b) (a := a) (γ := γ) x₂ y₁ y₂
  have : 0 < (y₂ - y₁) * exp (-integratingExponent b a γ x₂) :=
    mul_pos (sub_pos.2 hlt) (exp_pos _)
  change invariant b a γ x₁ y₁ < invariant b a γ x₂ y₂
  linarith

-- `φ' = e^{-g(f⁻¹(γ (1 + a y)))}` on `(0, y_a)`.
theorem hasDerivAt_peakMap (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb1 : γ < b 1) {y : ℝ} (hy : y ∈ Ioo 0 (peakBound b a γ)) :
    HasDerivAt (peakMap b a γ)
      (exp (-integratingExponent b a γ (susceptibleAtThreshold b a γ y))) y := by
  have hf := strictMonoOn_mul_rate hb_pos hb_mono
  have hv : 0 < γ * (1 + a * y) := by have := hy.1; positivity
  have hv1 : γ * (1 + a * y) < b 1 := by
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · subst ha0
      simpa using hb1
    · have hy2 : y < (b 1 - γ) / (a * γ) := by
        have := hy.2
        simp only [peakBound, ha0.ne', ite_false] at this
        exact this.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (mul_pos ha0 hγ)] at hy2
      nlinarith
  -- The inverse `g'` of `f(x) = x b(x)` on `[0, f(1)]`.
  set g' : ℝ → ℝ := Function.invFunOn (fun x => x * b x) (Icc 0 1) with hg'def
  have hspec : ∀ w ∈ Icc 0 (b 1), g' w ∈ Icc (0 : ℝ) 1 ∧ g' w * b (g' w) = w := fun w hw => by
    have hex := exists_mul_rate_eq hb_diff hw.1 hw.2
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq (f := fun x => x * b x) hex⟩
  have hleft : ∀ x ∈ Icc (0 : ℝ) 1, g' (x * b x) = x := fun x hx =>
    hf.injOn.leftInvOn_invFunOn hx
  have hg'mono : StrictMonoOn g' (Icc 0 (b 1)) := fun w₁ hw₁ w₂ hw₂ hlt => by
    by_contra hc
    push Not at hc
    have := hf.monotoneOn (hspec w₂ hw₂).1 (hspec w₁ hw₁).1 hc
    rw [(hspec w₁ hw₁).2, (hspec w₂ hw₂).2] at this
    linarith
  have hvI : γ * (1 + a * y) ∈ Icc 0 (b 1) := ⟨hv.le, hv1.le⟩
  have hx₀eq : susceptibleAtThreshold b a γ y = g' (γ * (1 + a * y)) := rfl
  obtain ⟨hm, he⟩ := hspec _ hvI
  have hx₀ : g' (γ * (1 + a * y)) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hm.1 fun h0 => ?_, lt_of_le_of_ne hm.2 fun h1 => ?_⟩
    · rw [← h0, zero_mul] at he
      linarith
    · rw [h1, one_mul] at he
      linarith
  have hnhds : Icc 0 (b 1) ∈ 𝓝 (γ * (1 + a * y)) := Icc_mem_nhds hv hv1
  have himage : g' '' Icc 0 (b 1) ∈ 𝓝 (g' (γ * (1 + a * y))) := by
    refine Filter.mem_of_superset (Icc_mem_nhds hx₀.1 hx₀.2) fun x hx => ?_
    refine ⟨x * b x, ⟨mul_nonneg hx.1 (hb_pos x hx).le, ?_⟩, hleft x hx⟩
    simpa using hf.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
  have hcont : ContinuousAt g' (γ * (1 + a * y)) :=
    hg'mono.continuousAt_of_image_mem_nhds hnhds himage
  set x₀ := g' (γ * (1 + a * y)) with hx₀def
  have hbd : HasDerivAt b (deriv b x₀) x₀ := (differentiableAt_rate hb_diff hx₀).hasDerivAt
  have hFd : HasDerivAt (fun x => x * b x) (1 * b x₀ + x₀ * deriv b x₀) x₀ :=
    (hasDerivAt_id' x₀).mul hbd
  have hb' : 0 ≤ deriv b x₀ := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx₀.1 hx₀.2)]
    exact hb_mono.derivWithin_nonneg
  have hF'pos : 0 < 1 * b x₀ + x₀ * deriv b x₀ := by
    have := hb_pos x₀ (Ioo_subset_Icc_self hx₀)
    have := hx₀.1
    positivity
  have hfg : ∀ᶠ w in 𝓝 (γ * (1 + a * y)), g' w * b (g' w) = w :=
    Filter.mem_of_superset hnhds fun w hw => (hspec w hw).2
  have hg'd := HasDerivAt.of_local_left_inverse (f := fun x => x * b x) hcont hFd
    hF'pos.ne' hfg
  -- The curve `y ↦ (f⁻¹(γ (1 + a y)), y)`.
  have hlin : HasDerivAt (fun y => γ * (1 + a * y)) (γ * (a * 1)) y :=
    (((hasDerivAt_id' y).const_mul a).const_add 1).const_mul γ
  have hxd : HasDerivAt (susceptibleAtThreshold b a γ)
      ((1 * b x₀ + x₀ * deriv b x₀)⁻¹ * (γ * (a * 1))) y := hg'd.comp y hlin
  have hcurve : HasDerivAt (fun y => (susceptibleAtThreshold b a γ y, y))
      ((1 * b x₀ + x₀ * deriv b x₀)⁻¹ * (γ * (a * 1)), 1) y := hxd.prodMk (hasDerivAt_id' y)
  have hψ : HasFDerivAt (fun p : ℝ × ℝ => invariant b a γ p.1 p.2)
      ((exp (-integratingExponent b a γ x₀) * rho b a γ x₀ y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        exp (-integratingExponent b a γ x₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (susceptibleAtThreshold b a γ y, y) :=
    hasFDerivAt_invariant (a := a) (γ := γ) hb_pos hb_diff hx₀ y
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun y => (susceptibleAtThreshold b a γ y, y))
    y hψ hcurve
  refine hcomp.congr_deriv ?_
  have hρ : rho b a γ x₀ y = 0 := by
    rw [rho_eq, sub_eq_zero, eq_comm, div_eq_one_iff_eq
      (mul_pos hx₀.1 (hb_pos x₀ (Ioo_subset_Icc_self hx₀))).ne']
    exact he.symm
  rw [hx₀def] at hρ
  simp [hρ, hx₀def, hx₀eq]

/-! ### Unimodality of the infected fraction -/

namespace IsSolution

variable {x y z : ℝ → ℝ}

theorem continuousOn_reproductionNumber (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) :
    ContinuousOn (fun t => reproductionNumber b a γ (x t) (y t)) (Ici 0) := by
  refine (h.continuousOn_susceptible.mul (h.continuousOn_rate_comp hb)).div
    (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul h.continuousOn_infected))) fun t ht => ?_
  exact (mul_pos hγ (h.one_add_mul_infected_pos ha hb hy0 ht)).ne'

theorem infected_deriv_eq (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) :
    b (x t) / (1 + a * y t) * x t * y t - γ * y t =
      (reproductionNumber b a γ (x t) (y t) - 1) * γ * y t := by
  have h1 := h.one_add_mul_infected_pos ha hb hy0 ht
  simp only [reproductionNumber]
  field_simp

-- Where `R = 1`, the reproduction number decreases strictly along the solution.
theorem hasDerivWithinAt_reproductionNumber (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x)
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hb_mono : MonotoneOn b (Icc 0 1))
    (hy0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) (hxt : x t ∈ Ioo (0 : ℝ) 1) (hyt : 0 < y t)
    (hr : reproductionNumber b a γ (x t) (y t) = 1) :
    ∃ r' < 0, HasDerivWithinAt (fun t => reproductionNumber b a γ (x t) (y t)) r' (Ici 0) t := by
  have hb := continuousOn_rate hb_diff
  obtain ⟨-, hxd, hyd, -⟩ := h t ht
  have hbd : HasDerivAt b (deriv b (x t)) (x t) :=
    (differentiableAt_rate hb_diff hxt).hasDerivAt
  have hb' : 0 ≤ deriv b (x t) := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hxt.1 hxt.2)]
    exact hb_mono.derivWithin_nonneg
  have hbx := hb_pos _ (Ioo_subset_Icc_self hxt)
  have hG := h.one_add_mul_infected_pos ha hb hy0 ht
  have hF : HasDerivWithinAt (fun t => x t * b (x t)) _ (Ici 0) t :=
    hxd.mul (hbd.comp_hasDerivWithinAt t hxd)
  have hGd : HasDerivWithinAt (fun t => γ * (1 + a * y t)) _ (Ici 0) t :=
    ((hyd.const_mul a).const_add 1).const_mul γ
  have hd : HasDerivWithinAt (fun t => x t * b (x t) / (γ * (1 + a * y t))) _ (Ici 0) t :=
    hF.div hGd (mul_pos hγ hG).ne'
  have hyd0 : b (x t) / (1 + a * y t) * x t * y t - γ * y t = 0 := by
    rw [h.infected_deriv_eq ha hγ hb hy0 ht, hr]
    ring
  refine ⟨_, ?_, hd⟩
  rw [hyd0]
  have hxdot : -(b (x t) / (1 + a * y t) * x t * y t) < 0 := by
    have := hxt.1
    rw [neg_lt_zero]
    positivity
  have hnum : (-(b (x t) / (1 + a * y t) * x t * y t) * b (x t) +
      x t * (deriv b (x t) * -(b (x t) / (1 + a * y t) * x t * y t))) < 0 := by
    have hpos : 0 < b (x t) + x t * deriv b (x t) := by
      have := hxt.1
      positivity
    nlinarith
  have hden : 0 < (γ * (1 + a * y t)) ^ 2 := by positivity
  apply div_neg_of_neg_of_pos _ hden
  have : 0 < γ * (1 + a * y t) := by positivity
  nlinarith


-- Once `R ≤ 1` along a solution with `y(0) > 0`, `R < 1` at every later time.
theorem reproductionNumber_lt_one (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hy0 : 0 < y 0) (hsum : x 0 + y 0 ≤ 1) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hr : reproductionNumber b a γ (x t₀) (y t₀) ≤ 1) {t : ℝ} (ht : t₀ < t) :
    reproductionNumber b a γ (x t) (y t) < 1 := by
  have hb := continuousOn_rate hb_diff
  rcases eq_or_lt_of_le (h 0 le_rfl).1.1 with hx0 | hx0
  · rw [h.susceptible_eq_zero ha hb hy0.le hx0.symm (ht₀.trans ht.le)]
    simp [reproductionNumber]
  have hx1 : x 0 < 1 := by linarith
  have hmem : ∀ s, 0 ≤ s → x s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨h.susceptible_pos ha hb hy0.le hx0 hs,
      ((h.antitoneOn_susceptible ha hb_pos hb hy0.le) (mem_Ici.2 le_rfl) hs hs).trans_lt hx1⟩
  set r : ℝ → ℝ := fun s => reproductionNumber b a γ (x s) (y s) with hrdef
  have hrc : ContinuousOn r (Ici 0) := h.continuousOn_reproductionNumber ha hγ hb hy0.le
  have hright : ∀ s, 0 ≤ s → r s = 1 → ∀ᶠ u in 𝓝[>] s, r u < 1 := fun s hs hrs => by
    obtain ⟨r', hr', hd⟩ := h.hasDerivWithinAt_reproductionNumber ha hγ hb_pos hb_diff hb_mono
      hy0.le hs (hmem s hs) (h.infected_pos ha hb hy0 hs) hrs
    have := eventually_lt_of_hasDerivWithinAt_neg (hd.mono (Ici_subset_Ici.2 hs)) hr'
    have hrs' : reproductionNumber b a γ (x s) (y s) = 1 := hrs
    rw [hrs'] at this
    exact this
  have hleft : ∀ s, 0 < s → r s = 1 → ¬ ∀ᶠ u in 𝓝[<] s, r u < 1 := fun s hs hrs hev => by
    obtain ⟨r', hr', hd⟩ := h.hasDerivWithinAt_reproductionNumber ha hγ hb_pos hb_diff hb_mono
      hy0.le hs.le (hmem s hs.le) (h.infected_pos ha hb hy0 hs.le) hrs
    have hrs' : reproductionNumber b a γ (x s) (y s) = 1 := hrs
    have := nonneg_of_hasDerivAt_of_eventually_lt (hd.hasDerivAt (Ici_mem_nhds hs))
      (by rw [hrs']; exact hev)
    linarith
  -- `R < 1` on a right neighbourhood of `t₀`.
  have hev₀ : ∀ᶠ u in 𝓝[>] t₀, r u < 1 := by
    rcases eq_or_lt_of_le hr with hr1 | hr1
    · exact hright t₀ ht₀ hr1
    · have htend : Tendsto r (𝓝[>] t₀) (𝓝 (r t₀)) :=
        (hrc t₀ ht₀).tendsto.mono_left (nhdsWithin_mono _ fun u hu => ht₀.trans (le_of_lt hu))
      exact htend.eventually (gt_mem_nhds hr1)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev₀
  set t₁ := (t₀ + min u t) / 2 with ht₁def
  have hmin : t₀ < min u t := lt_min hu ht
  have ht₀t₁ : t₀ < t₁ := by linarith
  have ht₁u : t₁ < min u t := by linarith
  have hrt₁ : r t₁ < 1 := hsub ⟨ht₀t₁, ht₁u.trans_le (min_le_left _ _)⟩
  have ht₁t : t₁ < t := ht₁u.trans_le (min_le_right _ _)
  by_contra hge
  push Not at hge
  set S : Set ℝ := Icc t₁ t ∩ r ⁻¹' Ici 1 with hS
  have hsubI : Icc t₁ t ⊆ Ici 0 := fun s hs => ht₀.trans (ht₀t₁.le.trans hs.1)
  have hSc : IsClosed S := (hrc.mono hsubI).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici
  have htS : t ∈ S := ⟨⟨ht₁t.le, le_rfl⟩, hge⟩
  set s₁ := sInf S with hs₁def
  have hSbdd : BddBelow S := ⟨t₁, fun s hs => hs.1.1⟩
  have hs₁ : s₁ ∈ S := hSc.csInf_mem ⟨t, htS⟩ hSbdd
  have hs₁t₁ : t₁ < s₁ := lt_of_le_of_ne hs₁.1.1 fun he => by
    have := hs₁.2
    rw [← he] at this
    exact not_le.2 hrt₁ this
  have hlt : ∀ s ∈ Ico t₁ s₁, r s < 1 := fun s hs => by
    by_contra hc
    push Not at hc
    exact not_le.2 hs.2 (csInf_le hSbdd ⟨⟨hs.1, hs.2.le.trans hs₁.1.2⟩, hc⟩)
  have hev₁ : ∀ᶠ u in 𝓝[<] s₁, r u < 1 :=
    Filter.mem_of_superset (Ico_mem_nhdsLT hs₁t₁) fun s hs => hlt s hs
  have hs₁pos : 0 < s₁ := ht₀.trans_lt (ht₀t₁.trans hs₁t₁)
  have hrs₁ : r s₁ = 1 := by
    refine le_antisymm ?_ hs₁.2
    have htend : Tendsto r (𝓝[<] s₁) (𝓝 (r s₁)) :=
      ((hrc s₁ hs₁pos.le).continuousAt (Ici_mem_nhds hs₁pos)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact le_of_tendsto htend (hev₁.mono fun _ h => h.le)
  exact hleft s₁ hs₁pos hrs₁ hev₁

theorem strictAntiOn_infected (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hy0 : 0 < y 0) (hsum : x 0 + y 0 ≤ 1) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hr : reproductionNumber b a γ (x t₀) (y t₀) ≤ 1) :
    StrictAntiOn y (Ici t₀) := by
  have hb := continuousOn_rate hb_diff
  refine strictAntiOn_of_deriv_neg (convex_Ici t₀)
    (h.continuousOn_infected.mono (Ici_subset_Ici.2 ht₀)) ?_
  rw [interior_Ici]
  intro t ht
  have htpos : 0 < t := ht₀.trans_lt ht
  rw [(h.hasDerivAt_of_pos htpos).2.1.deriv, h.infected_deriv_eq ha hγ hb hy0.le htpos.le]
  have h1 := h.reproductionNumber_lt_one ha hγ hb_pos hb_diff hb_mono hy0 hsum ht₀ hr ht
  have h2 := h.infected_pos ha hb hy0 htpos.le
  have : (reproductionNumber b a γ (x t) (y t) - 1) * γ < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hγ
  exact mul_neg_of_neg_of_pos this h2

theorem exists_peak_time (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hy0 : 0 < y 0) (hz0 : 0 ≤ z 0)
    (hsum : x 0 + y 0 + z 0 = 1) (hr0 : 1 < reproductionNumber b a γ (x 0) (y 0)) :
    ∃ th, 0 < th ∧ reproductionNumber b a γ (x th) (y th) = 1 ∧
      (∀ s ∈ Ico 0 th, 1 < reproductionNumber b a γ (x s) (y s)) ∧
      StrictMonoOn y (Icc 0 th) ∧ StrictAntiOn y (Ici th) := by
  have hb := continuousOn_rate hb_diff
  have hsum' : x 0 + y 0 ≤ 1 := by linarith
  set r : ℝ → ℝ := fun s => reproductionNumber b a γ (x s) (y s) with hrdef
  have hrc : ContinuousOn r (Ici 0) := h.continuousOn_reproductionNumber ha hγ hb hy0.le
  have hmono_of : ∀ T, (∀ s ∈ Ico 0 T, 1 < r s) → StrictMonoOn y (Icc 0 T) := fun T hT => by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
      (h.continuousOn_infected.mono Icc_subset_Ici_self) ?_
    rw [interior_Icc]
    intro t ht
    rw [(h.hasDerivAt_of_pos ht.1).2.1.deriv, h.infected_deriv_eq ha hγ hb hy0.le ht.1.le]
    have h1 := hT t ⟨ht.1.le, ht.2⟩
    have h2 := h.infected_pos ha hb hy0 ht.1.le
    have : 0 < (r t - 1) * γ := mul_pos (by linarith) hγ
    exact mul_pos this h2
  -- `R ≤ 1` at some time.
  have hex : ∃ s, 0 ≤ s ∧ r s ≤ 1 := by
    by_contra hne
    push Not at hne
    obtain ⟨xinf, -, hy, -⟩ := h.tendsto_infectionFree ha hγ hb_pos hb hy0.le hz0 hsum
    have hmono : StrictMonoOn y (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuousOn_infected ?_
      rw [interior_Ici]
      intro t ht
      rw [(h.hasDerivAt_of_pos ht).2.1.deriv, h.infected_deriv_eq ha hγ hb hy0.le ht.le]
      have h1 := hne t ht.le
      have h2 := h.infected_pos ha hb hy0 ht.le
      have : 0 < (r t - 1) * γ := mul_pos (by linarith) hγ
      exact mul_pos this h2
    have hev := (hy.eventually (gt_mem_nhds hy0)).and (eventually_ge_atTop (1 : ℝ))
    obtain ⟨s, hs, hs1⟩ := hev.exists
    have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (zero_le_one.trans hs1))
      (zero_lt_one.trans_le hs1)
    linarith
  set S : Set ℝ := Ici 0 ∩ r ⁻¹' Iic 1 with hS
  have hSc : IsClosed S := hrc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hSne : S.Nonempty := let ⟨s, hs, hrs⟩ := hex; ⟨s, hs, hrs⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  set th := sInf S with hthdef
  have hth : th ∈ S := hSc.csInf_mem hSne hSbdd
  have hthpos : 0 < th := lt_of_le_of_ne hth.1 fun he => by
    have := hth.2
    rw [← he] at this
    exact not_le.2 hr0 this
  have hgt : ∀ s ∈ Ico 0 th, 1 < r s := fun s hs => by
    by_contra hc
    push Not at hc
    exact not_le.2 hs.2 (csInf_le hSbdd ⟨hs.1, hc⟩)
  have hrth : r th = 1 := by
    refine le_antisymm hth.2 ?_
    have htend : Tendsto r (𝓝[<] th) (𝓝 (r th)) :=
      ((hrc th hthpos.le).continuousAt (Ici_mem_nhds hthpos)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact ge_of_tendsto htend (Filter.mem_of_superset (Ico_mem_nhdsLT hthpos)
      fun s hs => (hgt s hs).le)
  exact ⟨th, hthpos, hrth, hgt, hmono_of th hgt,
    h.strictAntiOn_infected ha hγ hb_pos hb_diff hb_mono hy0 hsum' hthpos.le hrth.le⟩


theorem le_peak_of_le_one (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hy0 : 0 < y 0) (hsum : x 0 + y 0 ≤ 1)
    (hr0 : reproductionNumber b a γ (x 0) (y 0) ≤ 1) {t : ℝ} (ht : 0 ≤ t) : y t ≤ y 0 :=
  (h.strictAntiOn_infected ha hγ hb_pos hb_diff hb_mono hy0 hsum le_rfl hr0).antitoneOn
    (mem_Ici.2 le_rfl) ht ht

theorem mul_rate_eq_of_reproductionNumber_eq_one {x y : ℝ} (hγ : 0 < γ) (hy : 0 < 1 + a * y)
    (hr : reproductionNumber b a γ x y = 1) : x * b x = γ * (1 + a * y) := by
  simp only [reproductionNumber] at hr
  rwa [div_eq_one_iff_eq (mul_pos hγ hy).ne'] at hr

theorem peak (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hb_mono : MonotoneOn b (Icc 0 1)) (hy0 : 0 < y 0) (hz0 : 0 ≤ z 0)
    (hsum : x 0 + y 0 + z 0 = 1) (hr0 : 1 < reproductionNumber b a γ (x 0) (y 0)) :
    γ < b 1 ∧ ∃ th, 0 < th ∧ (∀ t, 0 ≤ t → y t ≤ y th) ∧ y th ∈ Ioc 0 (peakBound b a γ) ∧
      peakMap b a γ (y th) = invariant b a γ (x 0) (y 0) ∧
      Function.invFunOn (peakMap b a γ) (Ioc 0 (peakBound b a γ))
        (invariant b a γ (x 0) (y 0)) = y th ∧
      x th * b (x th) = γ * (1 + a * y th) := by
  have hb := continuousOn_rate hb_diff
  have hx0I := (h 0 le_rfl).1
  have hf := strictMonoOn_mul_rate hb_pos hb_mono
  have hf1 : ∀ x ∈ Icc (0 : ℝ) 1, x * b x ≤ b 1 := fun x hx => by
    simpa using hf.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
  have hG0 := h.one_add_mul_infected_pos ha hb hy0.le le_rfl
  have hx0b : γ * (1 + a * y 0) < x 0 * b (x 0) := by
    simp only [reproductionNumber] at hr0
    rwa [one_lt_div (mul_pos hγ hG0)] at hr0
  have hb1 : γ < b 1 := by
    have : γ ≤ γ * (1 + a * y 0) := le_mul_of_one_le_right hγ.le (by nlinarith)
    linarith [hf1 _ hx0I]
  refine ⟨hb1, ?_⟩
  have hx0 : 0 < x 0 := lt_of_le_of_ne hx0I.1 fun he => by
    rw [← he, zero_mul] at hx0b
    have : 0 < γ * (1 + a * y 0) := by positivity
    linarith
  obtain ⟨th, hthpos, hrth, -, hinc, hdec⟩ :=
    h.exists_peak_time ha hγ hb_pos hb_diff hb_mono hy0 hz0 hsum hr0
  have hmax : ∀ t, 0 ≤ t → y t ≤ y th := fun t ht => by
    rcases le_total t th with htt | htt
    · exact hinc.monotoneOn ⟨ht, htt⟩ ⟨hthpos.le, le_rfl⟩ htt
    · exact hdec.antitoneOn (mem_Ici.2 le_rfl) htt htt
  have hGth := h.one_add_mul_infected_pos ha hb hy0.le hthpos.le
  have hxth := mul_rate_eq_of_reproductionNumber_eq_one hγ hGth hrth
  have hxthI := (h th hthpos.le).1
  have hyth : 0 < y th := h.infected_pos ha hb hy0 hthpos.le
  have hyth1 : y th ≤ 1 := by
    have h1 := h.add_add_eq hthpos.le
    have h2 := (h.monotoneOn_recovered hγ.le hb hy0.le) (mem_Ici.2 le_rfl) (mem_Ici.2 hthpos.le)
      hthpos.le
    linarith [hxthI.1]
  have hythB : y th ∈ Ioc 0 (peakBound b a γ) := by
    refine ⟨hyth, ?_⟩
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · subst ha0
      simpa [peakBound] using hyth1
    · simp only [peakBound, ha0.ne', ite_false]
      refine le_min hyth1 ?_
      rw [le_div_iff₀ (mul_pos ha0 hγ)]
      have := hf1 _ hxthI
      nlinarith
  have hφ : peakMap b a γ (y th) = invariant b a γ (x 0) (y 0) := by
    simp only [peakMap]
    rw [susceptibleAtThreshold_eq hb_pos hb_diff hb_mono hxthI hxth]
    exact h.invariant_eq ha hb_pos hb_diff hy0.le hx0 (by linarith) hthpos.le
  refine ⟨th, hthpos, hmax, hythB, hφ, ?_, hxth⟩
  rw [← hφ]
  exact (strictMonoOn_peakMap ha hγ hb_pos hb_diff hb_mono hb1).injOn.leftInvOn_invFunOn hythB

end IsSolution

end Domains.Biology.Epidemiology.BehavioralFeedbackSIR
