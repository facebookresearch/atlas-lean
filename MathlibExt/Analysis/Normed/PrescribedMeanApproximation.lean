/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform approximation with a prescribed mean

Subtracting a constant corrects the mean and minimizes the uniform error. The minimizer is
unique for full-support probability measures, but the centering map on the unit interval can
amplify uniform errors by a factor arbitrarily close to two.
-/

public section

open Set Filter MeasureTheory ContinuousMap
open scoped Topology unitInterval

namespace PrescribedMeanApproximation

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

private noncomputable def avg : C(X, ℝ) →L[ℝ] ℝ := L1.integralCLM.comp (ContinuousMap.toLp 1 μ ℝ)

private theorem avg_apply (f : C(X, ℝ)) : avg μ f = ∫ x, f x ∂μ := by
  change L1.integralCLM ((ContinuousMap.toLp 1 μ ℝ) f) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ (𝕜 := ℝ) f)

private theorem avg_const (r : ℝ) : avg μ (const X r) = r := by simp [avg_apply]

private theorem bound (f : C(X, ℝ)) : |avg μ f| ≤ ‖f‖ := by
  rw [avg_apply, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ f.norm_coe_le_norm)

/-- **Convexity and linearity of sets of functions with fixed mean.**
For a Borel probability measure on a compact space, the continuous real-valued functions of a
prescribed mean form a closed convex set in the uniform norm. This set is a vector subspace
if and only if the prescribed mean is zero.

Source: posed as exercises in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.1, Exercises 8.1.4, p. 18 (zero integral), and 8.1.16, p. 19 (unit integral), for the
unit interval. Closedness and the probability-space formulation for all means are derived here. -/
theorem fixed_mean_geometry (m : ℝ) :
    let A := {f : C(X, ℝ) | (∫ x, f x ∂μ) = m}
    IsClosed A ∧ Convex ℝ A ∧ ((∃ V : Submodule ℝ C(X, ℝ), (V : Set C(X, ℝ)) = A) ↔ m = 0) := by
  simp_rw [← avg_apply μ]
  exact ⟨isClosed_singleton.preimage (avg μ).continuous,
    (convex_singleton m).linear_preimage (avg μ).toLinearMap, ⟨fun ⟨V, hV⟩ => by
      have H : (0 : C(X, ℝ)) ∈ (V : Set C(X, ℝ)) := V.zero_mem
      rw [hV] at H; exact ((map_zero (avg μ)).symm.trans H).symm,
    fun h => ⟨(avg μ).ker, by subst m; rfl⟩⟩⟩

private theorem upper_eq [μ.IsOpenPosMeasure] (f : C(X, ℝ)) (r : ℝ)
    (h : ∀ x, f x ≤ r) (he : avg μ f = r) : ∀ x, f x = r := by
  have hi := f.continuous.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have ha := (integral_eq_iff_of_ae_le hi (integrable_const r) (ae_of_all μ h)).mp (by
    simpa [← avg_apply μ] using he)
  exact congrFun (Measure.eq_of_ae_eq ha f.continuous continuous_const)

private theorem saturated [μ.IsOpenPosMeasure] (f : C(X, ℝ)) (h : ‖f‖ = |avg μ f|) :
    ∀ x, f x = avg μ f := by
  rcases le_total 0 (avg μ f) with hs | hs
  · rw [abs_of_nonneg hs] at h
    apply upper_eq μ f _ _ rfl
    intro x; exact (le_abs_self _).trans ((f.norm_coe_le_norm x).trans h.le)
  · rw [abs_of_nonpos hs] at h
    have H := upper_eq μ (-f) (-(avg μ f)) (fun x => by
      change -(f x) ≤ -(avg μ f)
      exact (neg_le_abs (f x)).trans ((f.norm_coe_le_norm x).trans h.le)) (map_neg _ _)
    intro x; exact neg_inj.mp (H x)

/-- **Unique uniform approximation by a continuous function of prescribed mean.**
Let $\mu$ be a Borel probability measure on a compact space giving positive mass to every
nonempty open set. For continuous real $f$ write $a=\int f\,d\mu$. The least uniform distance
from $f$ to a continuous function of mean $m$ is $|a-m|$. It is attained by $f+(m-a)$, and
this is the only continuous function of that mean attaining it.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercises
8.1.4 and 8.1.16, pp. 18–19, consider the zero and unit integral sets on the unit interval.
The optimal distance, its unique minimizer, and full-support setting are derived here. -/
theorem unique_nearest [μ.IsOpenPosMeasure] (f : C(X, ℝ)) (m : ℝ) :
    let a := ∫ x, f x ∂μ
    let P := f + const X (m - a)
    (∫ x, P x ∂μ) = m ∧ dist f P = |a - m| ∧
      ∀ g : C(X, ℝ), (∫ x, g x ∂μ) = m → |a - m| ≤ dist f g ∧ (dist f g = |a - m| ↔ g = P) := by
  dsimp only; simp_rw [← avg_apply μ]
  let P := f + const X (m - avg μ f)
  have hm : avg μ P = m := by simp [P, map_add, avg_const]
  have lo (g : C(X, ℝ)) (hg : avg μ g = m) : |avg μ f - m| ≤ dist f g := by
    simpa [dist_eq_norm, map_sub, hg] using bound μ (f-g)
  have hp : dist f P = |avg μ f - m| := by
    refine le_antisymm ?_ (lo P hm)
    rw [dist_eq_norm, ContinuousMap.norm_le _ (abs_nonneg _)]
    intro x; simp [P, Real.norm_eq_abs, abs_sub_comm]
  refine ⟨hm, hp, fun g hg => ⟨lo g hg, ⟨fun he => ?_, fun e => e ▸ hp⟩⟩⟩
  have H := saturated μ (f - g) (by simpa only [map_sub, hg, dist_eq_norm] using he)
  ext x; change g x = f x + (m - avg μ f)
  have Hx := H x; rw [map_sub, hg, ContinuousMap.sub_apply] at Hx; linarith

/-- **The sharp uniform bound for subtracting the mean on the unit interval.**
For continuous real functions on $[0,1]$ with Lebesgue length, the least real constant $C$
with $\|f-\int_0^1 f\|_\infty\le C\|f\|_\infty$ for all $f$ is two.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.4, p. 18, poses the zero-integral subspace problem. The sharp norm of the centering
projection on that interval is derived here. -/
theorem isLeast_centering_bound : IsLeast {C : ℝ | ∀ f : C(I, ℝ),
    ‖f - const I (∫ x, f x)‖ ≤ C * ‖f‖} 2 := by
  refine ⟨fun f => ?_, fun C hC => ?_⟩
  · calc ‖f - const I (∫ x, f x)‖ ≤ ‖f‖ + ‖const I (∫ x, f x)‖ := norm_sub_le ..
         _ ≤ ‖f‖ + ‖f‖ := by
           gcongr
           apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
           intro x; exact (avg_apply volume f) ▸ bound volume f
         _ = 2 * ‖f‖ := by ring
  · let f (n : ℕ) : C(I, ℝ) := ⟨fun x => 2 * (x : ℝ)^n - 1, by fun_prop⟩
    have hunit (n : ℕ) : ‖f n‖ = 1 := by
      refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr ?_) ?_
      · intro x; change |2 * (x : ℝ)^n - 1| ≤ 1
        rw [abs_le]
        constructor <;> nlinarith [pow_nonneg x.2.1 n, pow_le_one₀ x.2.1 x.2.2 (n := n)]
      · have H := (f n).norm_coe_le_norm (1 : I)
        norm_num [f] at H ⊢; exact H
    have hmean (n : ℕ) : (∫ x, f n x) = 2 / (n + 1 : ℝ) - 1 := by
      have hx : Integrable (fun x : I => 2 * (x : ℝ)^n) :=
        (by fun_prop : Continuous (fun x : I => 2 * (x : ℝ)^n)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      change (∫ x : I, 2 * (x : ℝ)^n - 1) = _
      rw [integral_sub hx (integrable_const 1), integral_const_mul, integral_const,
        integral_subtype measurableSet_Icc (fun x : ℝ => x^n), integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; simp [div_eq_mul_inv]
    have hl (n : ℕ) : 2 - 2 / (n + 1 : ℝ) ≤ C := by
      have H := (f n - const I (∫ x, f n x)).norm_coe_le_norm (1 : I)
      have H' := H.trans (hC (f n)); rw [hmean, hunit, mul_one] at H'
      change |2 * (1 : ℝ) ^ n - 1 - (2 / (n + 1 : ℝ) - 1)| ≤ C at H'
      rw [one_pow, mul_one] at H'
      linarith [(le_abs_self _).trans H']
    have ht : Tendsto (fun n : ℕ => 2 - 2 / (n + 1 : ℝ)) atTop (𝓝 2) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul 2)
    exact le_of_tendsto ht (Eventually.of_forall hl)

end PrescribedMeanApproximation
