/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/b/Schwartz/Basic.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; kept only the rectangle-deformation
lemmas of the namespace `Complex`, moved here from
`MathlibExt/Geometry/SpherePacking/MagicFunction/Dim8/b/Schwartz.lean`; adapted the proofs to the
current Mathlib API and derived both deformation lemmas from one statement.
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Deforming rectangular contours to infinity

For `f` continuous on the half-strip `[x₁, x₂] × [y, ∞)` and holomorphic in its interior (off a
countable set), integrable along both vertical rays, and whose integrals along the horizontal
segments at height `m` tend to `0` as `m → ∞`, the bottom edge equals the difference of the two
vertical rays:
`∫_{x₁}^{x₂} f(x + iy) dx + i ∫_y^∞ f(x₂ + it) dt - i ∫_y^∞ f(x₁ + it) dt = 0`.

## Main statements
* `Complex.rect_deform_of_tendsto_top`: the deformation identity, assuming that the top-edge
  integrals tend to `0`.
* `Complex.integral_boundary_open_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on`:
  the deformation identity, assuming that `f` is holomorphic off a countable set and tends to `0`
  uniformly as `Im z → ∞`.
-/

namespace Complex

open Complex Set Real intervalIntegral Metric Filter MeasureTheory
open scoped Interval Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {x₁ x₂ : ℝ} (y : ℝ)

/-- Cauchy's theorem on the rectangle `[x₁, x₂] × [y, m]`, written as bottom minus top plus right
minus left. -/
private lemma integral_boundary_rect_sub_eq_zero (hcont : ContinuousOn f ([[x₁, x₂]] ×ℂ (Ici y)))
    (s : Set ℂ) (hs : s.Countable)
    (hdiff : ∀ x ∈ ((Ioo (min x₁ x₂) (max x₁ x₂)) ×ℂ (Ioi y)) \ s, DifferentiableAt ℂ f x)
    (m : ℝ) (hm : m ≥ y) :
    (∫ (x : ℝ) in x₁..x₂, f (x + y * I)) - (∫ (x : ℝ) in x₁..x₂, f (x + m * I))
      + (I • ∫ (t : ℝ) in y..m, f (x₂ + t * I)) - (I • ∫ (t : ℝ) in y..m, f (x₁ + t * I))
    = 0 := by
  simpa using
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f (x₁ + y * I)
      (x₂ + m * I) s hs
      (hcont.mono (by
        rw [reProdIm_subset_iff]
        gcongr
        · simp
        · simpa [uIcc_of_le hm] using (Icc_subset_Ici_self : Icc y m ⊆ Ici y)))
      (fun z hz => by
        obtain ⟨hz, hzns⟩ : z ∈ Ioo (min x₁ x₂) (max x₁ x₂) ×ℂ Ioo (min y m) (max y m) ∧ z ∉ s := by
          simpa using hz
        refine hdiff z ⟨?_, hzns⟩
        rw [mem_reProdIm] at hz ⊢
        exact ⟨hz.1, by simpa [min_eq_left hm] using (mem_Ioo.1 hz.2).1⟩)

/-- The deformation statement off a countable set, assuming the top-edge integrals tend to
`0`. -/
private theorem rect_deform_of_tendsto_top_of_countable
    (hcont : ContinuousOn f ([[x₁, x₂]] ×ℂ (Ici y))) (s : Set ℂ) (hs : s.Countable)
    (hdiff : ∀ x ∈ ((Ioo (min x₁ x₂) (max x₁ x₂)) ×ℂ (Ioi y)) \ s, DifferentiableAt ℂ f x)
    (hint₁ : IntegrableOn (fun (t : ℝ) ↦ f (x₁ + t * I)) (Ioi y) volume)
    (hint₂ : IntegrableOn (fun (t : ℝ) ↦ f (x₂ + t * I)) (Ioi y) volume)
    (htop : Tendsto (fun m : ℝ => ∫ x in x₁..x₂, f (x + m * I)) atTop (𝓝 0)) :
    (∫ (x : ℝ) in x₁..x₂, f (x + y * I)) + (I • ∫ (t : ℝ) in Ioi y, f (x₂ + t * I))
      - (I • ∫ (t : ℝ) in Ioi y, f (x₁ + t * I)) = 0 := by
  have hEq :
      (fun m : ℝ =>
          (∫ x in x₁..x₂, f (x + y * I)) + (I • ∫ t in y..m, f (x₂ + t * I)) -
            (I • ∫ t in y..m, f (x₁ + t * I))) =ᶠ[atTop]
        fun m : ℝ => ∫ x in x₁..x₂, f (x + m * I) := by
    filter_upwards [eventually_ge_atTop y] with m hm
    have hr := integral_boundary_rect_sub_eq_zero y hcont s hs hdiff m hm
    grind only
  simpa using tendsto_nhds_unique
    ((tendsto_const_nhds.add ((intervalIntegral_tendsto_integral_Ioi y hint₂
      tendsto_id).const_smul I)).sub
      ((intervalIntegral_tendsto_integral_Ioi y hint₁ tendsto_id).const_smul I))
    ((tendsto_congr' hEq).2 htop)

/-- **Deformation of open rectangular contours** under integrability of `f` along both verticals:
if `f` is continuous on `[x₁, x₂] × [y, ∞)`, holomorphic in its interior off a countable set `s`,
integrable along both vertical rays, and `‖f z‖ → 0` uniformly as `Im z → ∞`, then
`∫_{x₁}^{x₂} f(x + iy) dx + i ∫_y^∞ f(x₂ + it) dt - i ∫_y^∞ f(x₁ + it) dt = 0`. -/
public theorem
    integral_boundary_open_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
    (hcont : ContinuousOn f ([[x₁, x₂]] ×ℂ (Ici y))) (s : Set ℂ) (hs : s.Countable)
    (hdiff : ∀ x ∈ ((Ioo (min x₁ x₂) (max x₁ x₂)) ×ℂ (Ioi y)) \ s, DifferentiableAt ℂ f x)
    (hint₁ : IntegrableOn (fun (t : ℝ) ↦ f (x₁ + t * I)) (Ioi y) volume)
    (hint₂ : IntegrableOn (fun (t : ℝ) ↦ f (x₂ + t * I)) (Ioi y) volume)
    (htendsto : ∀ ε > 0, ∃ M : ℝ, ∀ z : ℂ, M ≤ z.im → ‖f z‖ < ε) :
    (∫ (x : ℝ) in x₁..x₂, f (x + y * I)) + (I • ∫ (t : ℝ) in Ioi y, f (x₂ + t * I))
      - (I • ∫ (t : ℝ) in Ioi y, f (x₁ + t * I)) = 0 := by
  refine rect_deform_of_tendsto_top_of_countable y hcont s hs hdiff hint₁ hint₂ ?_
  by_cases h : x₁ = x₂
  · subst h; simp
  simp only [NormedAddGroup.tendsto_nhds_zero, eventually_atTop]
  intro ε hε
  have hx : 0 < |x₂ - x₁| := abs_sub_pos.mpr (ne_comm.mp h)
  obtain ⟨M, hM⟩ :=
    htendsto ((1 / 2 : ℝ) * (ε / |x₂ - x₁|)) (mul_pos (by norm_num) (div_pos hε hx))
  refine ⟨M, fun m hm => ?_⟩
  calc ‖∫ (x : ℝ) in x₁..x₂, f (x + m * I)‖
  _ ≤ ((1 / 2) * (ε / |x₂ - x₁|)) * |x₂ - x₁| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ =>
        (hM (x + m * I) (by simpa using hm)).le
  _ < ε := by field_simp [hx.ne']; linarith

/-- Rectangle deformation when the top-edge integral tends to `0` as the height tends to `∞`: if
`f` is continuous on `[x₁, x₂] × [y, ∞)`, holomorphic in its interior and integrable along both
vertical rays, then
`∫_{x₁}^{x₂} f(x + iy) dx + i ∫_y^∞ f(x₂ + it) dt - i ∫_y^∞ f(x₁ + it) dt = 0`. -/
public theorem rect_deform_of_tendsto_top {f : ℂ → E} {x₁ x₂ y : ℝ}
    (hcont : ContinuousOn f (Set.uIcc x₁ x₂ ×ℂ Set.Ici y))
    (hdiff :
      ∀ z ∈ (Set.Ioo (min x₁ x₂) (max x₁ x₂) ×ℂ Set.Ioi y), DifferentiableAt ℂ f z)
    (hint₁ :
      IntegrableOn (fun t : ℝ => f ((x₁ : ℂ) + (t : ℂ) * I)) (Set.Ioi y) volume)
    (hint₂ :
      IntegrableOn (fun t : ℝ => f ((x₂ : ℂ) + (t : ℂ) * I)) (Set.Ioi y) volume)
    (htop :
      Tendsto (fun m : ℝ => ∫ x in x₁..x₂, f ((x : ℂ) + (m : ℂ) * I)) atTop (𝓝 0)) :
    (∫ x in x₁..x₂, f ((x : ℂ) + (y : ℂ) * I)) +
          (I • ∫ t in Set.Ioi y, f ((x₂ : ℂ) + (t : ℂ) * I)) -
            (I • ∫ t in Set.Ioi y, f ((x₁ : ℂ) + (t : ℂ) * I)) = 0 :=
  rect_deform_of_tendsto_top_of_countable y hcont ∅ countable_empty
    (fun z hz => hdiff z hz.1) hint₁ hint₂ htop

end Complex
