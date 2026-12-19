/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The partial derivatives of the planar quotient and their distribution

For the quotient $xy/(x^2+y^2)$, with value zero at zero, both coordinate derivatives exist
at every point, though neither is continuous at zero. Their Euclidean length on a ray with
polar coordinates $(r,\theta)$ is $|\cos(2\theta)|/r$ for $r>0$. Integration in polar
coordinates gives the exact area of every positive superlevel set of this length.
-/

public section

open Set Filter MeasureTheory Real
open scoped Topology ENNReal

namespace AngularGradientTail

local notation "q" => (fun x y : ℝ => x * y / (x ^ 2 + y ^ 2))
local notation "dx" => (fun p : ℝ × ℝ => deriv (fun u => q u (Prod.snd p)) (Prod.fst p))
local notation "dy" => (fun p : ℝ × ℝ => deriv (fun v => q (Prod.fst p) v) (Prod.snd p))
local notation "G" => (fun p : ℝ × ℝ => √((dx p) ^ 2 + (dy p) ^ 2))

private theorem dx_at (x y : ℝ) : HasDerivAt (fun t => q t y)
    (y * (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) x := by
  by_cases hd : x ^ 2 + y ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ := sq_add_sq_eq_zero.mp hd; simp [hasDerivAt_const]
  · have hd' := ((hasDerivAt_id x).mul_const y).fun_div
      (((hasDerivAt_id x).pow 2).add_const (y ^ 2)) hd
    convert hd' using 1 <;> dsimp
    ring

/-- **Coordinate derivatives of the planar quotient, including the origin.**
Let $q(x,y)=xy/(x^2+y^2)$ off the origin and $q(0,0)=0$. For all real $x,y$, its two
coordinate derivatives exist. They are $y(y^2-x^2)/(x^2+y^2)^2$ and
$x(x^2-y^2)/(x^2+y^2)^2$, respectively, with both expressions interpreted as zero at zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise
8.4.2, p. 50, asks for both coordinate derivatives at all points. The formulas are computed
here. -/
theorem partials (x y : ℝ) :
    HasDerivAt (fun u => q u y) (y * (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) x ∧
    HasDerivAt (q x) (x * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y := by
  refine ⟨dx_at x y, ?_⟩
  have h := dx_at y x
  rw [add_comm (y ^ 2)] at h
  exact h.congr_of_eventuallyEq (.of_forall fun t => by dsimp; rw [mul_comm x t, add_comm (x ^ 2)])

private theorem singular {f : ℝ × ℝ → ℝ} {p : ℝ → ℝ × ℝ} (hp : Continuous p) (h0 : p 0 = 0)
    (hf : ∀ t, t ≠ 0 → f (p t) * t = 1) : ¬ ContinuousAt f 0 := by
  intro H; rw [← h0] at H
  have h := ((H.comp hp.continuousAt).mul continuousAt_id).continuousWithinAt
    (s := ({0}ᶜ : Set ℝ))
  have he : (fun t => f (p t) * t) =ᶠ[𝓝[≠] 0] fun _ => 1 :=
    Filter.mem_of_superset self_mem_nhdsWithin fun t ht => hf t ht
  have h1 := tendsto_nhds_unique h.tendsto he.tendsto; simp at h1

/-- **Neither coordinate derivative of the planar quotient is continuous at zero.**
Let $q(x,y)=xy/(x^2+y^2)$ away from the origin, with $q(0,0)=0$. Neither $\partial_x q$ nor
$\partial_y q$, regarded as functions on the real plane, is continuous at the origin.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise
8.4.2, p. 50, asks to prove discontinuity of the coordinate derivatives. -/
theorem not_continuousAt : ¬ ContinuousAt dx 0 ∧ ¬ ContinuousAt dy 0 := by
  constructor
  · apply singular (p := fun t => (0, t)) (continuous_const.prodMk continuous_id) rfl
    intro t ht; change deriv (fun u => q u t) 0 * t = 1; rw [(partials 0 t).1.deriv]
    field_simp [ht]; ring
  · apply singular (p := fun t => (t, 0)) (continuous_id.prodMk continuous_const) rfl
    intro t ht; change deriv (q t) 0 * t = 1; rw [(partials t 0).2.deriv]
    field_simp [ht]; ring

private theorem polar (r θ : ℝ) (hr : 0 < r) :
    G (polarCoord.symm (r, θ)) = |cos (2 * θ)| / r := by
  let c := cos θ; let s := sin θ
  have h : c ^ 2 + s ^ 2 = 1 := cos_sq_add_sin_sq θ
  change √((deriv (fun u => q u (r * s)) (r * c)) ^ 2 + (deriv (q (r * c)) (r * s)) ^ 2) = _
  rw [(partials _ _).1.deriv, (partials _ _).2.deriv, cos_two_mul']
  change √(_) = |c ^ 2 - s ^ 2| / r
  have hd : (r * c) ^ 2 + (r * s) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * h
  rw [hd, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  field_simp [hr.ne']; rw [sq_abs]; linear_combination (c ^ 2 - s ^ 2) ^ 2 * h

private theorem radial (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal r = ENNReal.ofReal (R ^ 2 / 2) := by
  have hi : IntegrableOn (fun r : ℝ => r) (Ioo 0 R) :=
    continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun _ h => h.1.le)]
  congr 1
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR, integral_id]
  ring

/-- **Exact area above a given gradient magnitude for the planar quotient.**
Let $q(x,y)=xy/(x^2+y^2)$ off zero and $q(0,0)=0$. For every $a>0$, the Lebesgue area of
points where $\sqrt{(\partial_x q)^2+(\partial_y q)^2}>a$ is $\pi/(2a^2)$.

Source: proved here. -/
theorem superlevel_area {a : ℝ} (ha : 0 < a) :
    volume {p : ℝ × ℝ | a < G p} = ENNReal.ofReal (π / (2 * a ^ 2)) := by
  let T := {p : ℝ × ℝ | a < G p}
  let R := fun θ => |cos (2 * θ)| / a
  have hR : Continuous R := by dsimp [R]; fun_prop
  have hT : MeasurableSet T := by
    change MeasurableSet {p : ℝ × ℝ | a < √(_ + _)}
    simp_rw [(partials _ _).1.deriv, (partials _ _).2.deriv]
    apply measurableSet_lt measurable_const; fun_prop
  let S := {p : ℝ × ℝ | p.1 < R p.2}
  let F := S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1)
  have hm : Measurable F := measurable_fst.ennreal_ofReal.indicator
    (measurableSet_lt measurable_fst (hR.measurable.comp measurable_snd))
  rw [← lintegral_indicator_one hT, ← lintegral_comp_polarCoord_symm]
  trans ∫⁻ p in polarCoord.target, F p
  · apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp; obtain ⟨r, θ⟩ := p; have hr : 0 < r := hp.1
    have he : polarCoord.symm (r, θ) ∈ T ↔ (r, θ) ∈ S := by
      change a < G (polarCoord.symm (r, θ)) ↔ r < |cos (2 * θ)| / a
      rw [polar r θ hr, lt_div_iff₀ hr, lt_div_iff₀ ha, mul_comm]
    by_cases h : (r, θ) ∈ S
    · simp only [F, indicator_of_mem h, indicator_of_mem (he.mpr h), Pi.one_apply, smul_eq_mul,
        mul_one]
    · simp only [F, indicator_of_notMem h, indicator_of_notMem (he.not.mpr h), smul_zero]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, F p) = _
  rw [Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod_symm F hm.aemeasurable]
  trans ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (R θ ^ 2 / 2)
  · apply lintegral_congr; intro θ
    have he (r : ℝ) : F (r, θ) = (Iio (R θ)).indicator ENNReal.ofReal r := by
      by_cases h : r < R θ <;> simp [F, S, Set.indicator, h]
    simp_rw [he]; rw [setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi]
    exact radial _ (div_nonneg (abs_nonneg _) ha.le)
  have hC : Continuous (fun θ => R θ ^ 2 / 2) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hC.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (.of_forall fun θ => by positivity)]
  congr 1
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have he (θ : ℝ) : R θ ^ 2 / 2 = cos (2 * θ) ^ 2 / (2 * a ^ 2) := by
    dsimp [R]; rw [div_pow, sq_abs]; ring
  simp_rw [he]; rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left
    (fun θ => cos θ ^ 2) (by norm_num : (2 : ℝ) ≠ 0), integral_cos_sq]
  simp [mul_neg, sin_two_pi, smul_eq_mul]

end AngularGradientTail
