/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Displacements compatible with two endpoint velocities -/

public section

open Set MeasureTheory intervalIntegral
open scoped NNReal

namespace Real

private def cap (k T u w t : ℝ) := min (u + k * t) (w + k * (T - t))

private lemma cap_lipschitz (K : ℝ≥0) (T u w : ℝ) : LipschitzWith K (cap K T u w) := by
  have aff (c m : ℝ) (hm : |m| = K) : LipschitzWith K (fun t : ℝ => c + m * t) := by
    apply LipschitzWith.of_dist_le_mul; intro x y
    simp only [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hm, le_refl]
  have h₁ := aff u K (abs_of_nonneg K.coe_nonneg)
  have h₂ := aff (w + K * T) (-K) (by rw [abs_neg, abs_of_nonneg K.coe_nonneg])
  have he : cap K T u w = fun t : ℝ => min (u + K * t) (w + K * T + (-K : ℝ) * t) := by
    funext t; unfold cap; congr 1; ring
  rw [he]; simpa only [max_self] using h₁.min h₂

private lemma integral_affine (a b m c : ℝ) : (∫ t in a..b, c + m * t) =
    c * (b - a) + m * (b ^ 2 - a ^ 2) / 2 := by
  have h : IntervalIntegrable (fun t : ℝ => m * t) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [integral_add (continuous_const.intervalIntegrable _ _) h, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]; ring

private lemma cap_area {k T u w : ℝ} (hk : 0 < k) (hvel : |w - u| ≤ k * T) :
    (∫ t in (0 : ℝ)..T, cap k T u w t) =
      T * (u + w) / 2 + ((k * T) ^ 2 - (w - u) ^ 2) / (4 * k) := by
  let c := (w - u + k * T) / (2 * k)
  have hswitch : 2 * k * c = w - u + k * T := by dsimp [c]; field_simp
  have hc₀ : 0 ≤ c := div_nonneg (by linarith [(abs_le.mp hvel).1]) (by positivity)
  have hcT : c ≤ T := (div_le_iff₀ (by positivity : 0 < 2 * k)).mpr
    (by linarith [(abs_le.mp hvel).2])
  have hcont : Continuous (cap k T u w) := by unfold cap; fun_prop
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 c)
    (hcont.intervalIntegrable c T)]
  have hl : (∫ t in (0 : ℝ)..c, cap k T u w t) = ∫ t in (0 : ℝ)..c, u + k*t := by
    apply integral_congr; rw [uIcc_of_le hc₀]; intro t ht
    exact min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hk.le])
  have hr : (∫ t in c..T, cap k T u w t) = ∫ t in c..T, (w+k*T) + (-k)*t := by
    apply integral_congr; rw [uIcc_of_le hcT]; intro t ht
    change min _ _ = _; rw [min_eq_right (by nlinarith [mul_le_mul_of_nonneg_left ht.1 hk.le] :
      w + k*(T-t) ≤ u + k*t)]; ring
  rw [hl, hr, integral_affine, integral_affine]
  dsimp [c]; field_simp; ring

private lemma le_cap {K : ℝ≥0} {T u w : ℝ} {v : ℝ → ℝ} (hv : LipschitzWith K v)
    (h₀ : v 0 = u) (hT : v T = w) {t : ℝ} (ht : t ∈ Icc 0 T) : v t ≤ cap K T u w t := by
  have hl := hv.dist_le_mul t 0; have hr := hv.dist_le_mul t T
  rw [h₀, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hl
  rw [hT, Real.dist_eq, Real.dist_eq, abs_sub_comm t T, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hr
  exact le_min (by linarith [(abs_le.mp hl).2]) (by linarith [(abs_le.mp hr).2])

/-- **Displacements with prescribed endpoint velocities and a Lipschitz velocity bound.**
Fix $T>0$, $K>0$ and real numbers $u,w,D$. There exists a differentiable $x:\mathbb R\to\mathbb R$
with globally $K$-Lipschitz derivative, $x(0)=0$, $x(T)=D$, $x'(0)=u$ and $x'(T)=w$, if and
only if $|w-u|\le KT$ and
$$\left|D-\frac{T(u+w)}2\right|\le \frac{(KT)^2-(w-u)^2}{4K}.$$

Source: proved here. -/
theorem exists_motion_endpoint_velocity_iff {T : ℝ} (hT : 0 < T) {K : ℝ≥0} (hK : 0 < K)
    (u w D : ℝ) : (∃ x : ℝ → ℝ, Differentiable ℝ x ∧ LipschitzWith K (deriv x) ∧
      x 0 = 0 ∧ x T = D ∧ deriv x 0 = u ∧ deriv x T = w) ↔
      |w - u| ≤ K * T ∧ |D - T * (u + w) / 2| ≤
        (((K : ℝ) * T) ^ 2 - (w - u) ^ 2) / (4 * K) := by
  let U := cap K T u w
  let L := fun t => -cap K T (-u) (-w) t
  have hU : LipschitzWith K U := cap_lipschitz K T u w
  have hL : LipschitzWith K L := (cap_lipschitz K T (-u) (-w)).neg
  let C := T * (u + w) / 2
  let R := (((K : ℝ) * T) ^ 2 - (w - u) ^ 2) / (4 * K)
  have har (hv : |w - u| ≤ K * T) : (∫ t in (0 : ℝ)..T, U t) = C + R ∧
      (∫ t in (0 : ℝ)..T, L t) = C - R := by
    have hn : |-w - -u| ≤ K * T := by rwa [neg_sub_neg, abs_sub_comm]
    refine ⟨cap_area hK hv, ?_⟩
    dsimp only [L]; rw [intervalIntegral.integral_neg, cap_area (k := (K : ℝ)) hK hn]
    dsimp [C, R]; ring
  constructor
  · rintro ⟨x, hx, hv, hx₀, hxT, hv₀, hvT⟩
    have hw := hv.dist_le_mul T 0
    rw [hvT, hv₀, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hT] at hw
    refine ⟨hw, ?_⟩
    obtain ⟨hup, hlo⟩ := har hw
    have hI := hv.continuous.intervalIntegrable (μ := volume) 0 T
    have hD := integral_eq_sub_of_hasDerivAt (fun t _ => (hx t).hasDerivAt) hI
    rw [hx₀, hxT, sub_zero] at hD
    have h₁ := integral_mono_on hT.le hI (hU.continuous.intervalIntegrable _ _)
      (fun _ ht => le_cap hv hv₀ hvT ht)
    have h₂ := integral_mono_on hT.le (hL.continuous.intervalIntegrable _ _) hI (fun t ht =>
      neg_le.mp (le_cap hv.neg (by simp [hv₀]) (by simp [hvT]) ht))
    change |D-C| ≤ R; rw [hD, hup] at h₁; rw [hD, hlo] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨hw, hD⟩
    obtain ⟨hup, hlo⟩ := har hw
    change |D - C| ≤ R at hD
    have hDC : D ∈ Icc (C - R) (C + R) := ⟨by linarith [(abs_le.mp hD).1],
      by linarith [(abs_le.mp hD).2]⟩
    have hθ := intermediate_value_Icc (f := fun θ : ℝ => (1-θ)*(C-R) + θ*(C+R)) zero_le_one
      (by fun_prop)
    obtain ⟨θ, hθ, he⟩ := hθ (by simpa using hDC)
    let v (t : ℝ) := (1-θ)*L t + θ*U t
    have hv : LipschitzWith K v := by
      apply LipschitzWith.of_dist_le_mul; intro t s
      have hl := hL.dist_le_mul t s; have hu := hU.dist_le_mul t s
      simp only [Real.dist_eq] at hl hu ⊢
      calc
        _ = |(1-θ)*(L t-L s) + θ*(U t-U s)| := by congr 1; dsimp [v]; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
                    nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hθ.2),
                      mul_le_mul_of_nonneg_left hu hθ.1]
    have hends (u w : ℝ) (h : |w-u| ≤ K*T) : cap K T u w 0 = u ∧ cap K T u w T = w := by
      simp only [cap, mul_zero, add_zero, sub_zero, sub_self]; exact
        ⟨min_eq_left (by linarith [(abs_le.mp h).1]), min_eq_right (by linarith [(abs_le.mp h).2])⟩
    obtain ⟨hu₀, huT⟩ := hends u w hw
    obtain ⟨hl₀, hlT⟩ := hends (-u) (-w) (by rwa [neg_sub_neg, abs_sub_comm])
    have hint : (∫ t in (0 : ℝ)..T, v t) = D := by
      dsimp [v]; rw [integral_add ((hL.continuous.intervalIntegrable _ _).const_mul _)
        ((hU.continuous.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hlo, hup]; exact he
    let x (s : ℝ) := ∫ t in (0 : ℝ)..s, v t
    have hder (s : ℝ) : HasDerivAt x (v s) s :=
      (hv.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
    have hd : deriv x = v := funext fun s => (hder s).deriv
    refine ⟨x, fun s => (hder s).differentiableAt, hd ▸ hv, by simp [x], hint, ?_, ?_⟩
    · rw [hd]; dsimp [v,L,U]; rw [hu₀, hl₀]; ring
    · rw [hd]; dsimp [v,L,U]; rw [huT, hlT]; ring

end Real
