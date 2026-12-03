/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Brocard points and angle

The cotangents of the three angles at the vertices about an interior point are related by a
cycle of barycentric ratios. Multiplying the ratios yields a strictly monotone product, which
forces the common cotangent and determines the point.

See R. A. Johnson, *Modern Geometry*, §§433–434.
-/

public section

namespace EuclideanGeometry

private lemma mul_three_strict {u₁ u₂ u₃ v₁ v₂ v₃ : ℝ}
    (hp₁ : 0 < u₁) (hp₂ : 0 < u₂) (hp₃ : 0 < u₃)
    (h₁ : u₁ < v₁) (h₂ : u₂ < v₂) (h₃ : u₃ < v₃) : u₁ * u₂ * u₃ < v₁ * v₂ * v₃ := by
  have hv₁ : 0 < v₁ := hp₁.trans h₁
  have hv₂ : 0 < v₂ := hp₂.trans h₂
  calc
    u₁ * u₂ * u₃ < v₁ * u₂ * u₃ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₁ hp₂) hp₃
    _ < v₁ * v₂ * u₃ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₂ hv₁) hp₃
    _ < v₁ * v₂ * v₃ := mul_lt_mul_of_pos_left h₃ (mul_pos hv₁ hv₂)

private lemma common_cotangent {a b c dA dB dC M x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hA : M - dA = c * (y / z)) (hB : M - dB = a * (z / x))
    (hC : M - dC = b * (x / y)) (hAB : dA + a = dB + b) (hAC : dA + a = dC + c) :
    M = dA + a := by
  have hprod : (M - dA) * (M - dB) * (M - dC) = a * b * c := by
    rw [hA, hB, hC]
    field_simp
  rcases lt_trichotomy M (dA + a) with h | h | h
  · have h₁ : 0 < M - dA := hA ▸ mul_pos hc (div_pos hy hz)
    have h₂ : 0 < M - dB := hB ▸ mul_pos ha (div_pos hz hx)
    have h₃ : 0 < M - dC := hC ▸ mul_pos hb (div_pos hx hy)
    have h' := mul_three_strict h₁ h₂ h₃ (show M - dA < a by linarith)
      (show M - dB < b by linarith) (show M - dC < c by linarith)
    exact (ne_of_lt h') hprod |>.elim
  · exact h
  · have h' := mul_three_strict ha hb hc (show a < M - dA by linarith)
      (show b < M - dB by linarith) (show c < M - dC by linarith)
    exact (ne_of_gt h') hprod |>.elim

private lemma positive_sin_of_cotangent_eq {θ ψ : ℝ} (hθ : 0 < Real.sin θ) (hψ : 0 < Real.sin ψ)
    (h : Real.cos θ / Real.sin θ = Real.cos ψ / Real.sin ψ) :
    Real.cos θ = Real.cos ψ := by
  have q := (div_eq_div_iff hθ.ne' hψ.ne').mp h
  have hq := congrArg (· ^ 2) q
  rw [mul_pow, mul_pow] at hq
  have h₁ := Real.sin_sq_add_cos_sq θ
  have h₂ := Real.sin_sq_add_cos_sq ψ
  have he : Real.sin θ ^ 2 = Real.sin ψ ^ 2 := by
    nlinarith [congrArg (Real.sin ψ ^ 2 * ·) h₁, congrArg (Real.sin θ ^ 2 * ·) h₂]
  have hs : Real.sin θ = Real.sin ψ := by nlinarith
  exact mul_right_cancel₀ hψ.ne' (by simpa only [hs] using q)

open scoped RealInnerProductSpace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma sin_angle_times_norms [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (u v : V) :
    Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) = |o.areaForm u v| := by
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm]
  simp only [real_inner_self_eq_norm_mul_norm]
  have h : (‖u‖ * ‖u‖) * (‖v‖ * ‖v‖) - ⟪u, v⟫ * ⟪u, v⟫ = o.areaForm u v ^ 2 := by
    nlinarith [o.inner_sq_add_areaForm_sq u v]
  rw [h, Real.sqrt_sq_eq_abs]

private lemma sin_pos_and_cot_mul_area [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) {u v : V} (h : o.areaForm u v ≠ 0) :
    0 < Real.sin (InnerProductGeometry.angle u v) ∧
    (Real.cos (InnerProductGeometry.angle u v) / Real.sin (InnerProductGeometry.angle u v)) *
      |o.areaForm u v| = ⟪u, v⟫ := by
  have hn := sin_angle_times_norms o u v
  have hp : 0 < Real.sin (InnerProductGeometry.angle u v) := by
    by_contra! hs
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hs (by positivity)))
      (hn ▸ abs_pos.mpr h)
  refine ⟨hp, ?_⟩
  rw [← hn, ← mul_assoc, div_mul_cancel₀ _ hp.ne',
    InnerProductGeometry.cos_angle_mul_norm_mul_norm]

private lemma vertex_cotangent [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) {A B C X : P} {r s : ℝ} (hs : 0 < s)
    (harea : o.areaForm (B -ᵥ A) (C -ᵥ A) ≠ 0)
    (hX : X -ᵥ A = r • (B -ᵥ A) + s • (C -ᵥ A)) :
    0 < Real.sin (∠ X A B) ∧
    Real.cos (∠ X A B) / Real.sin (∠ X A B) * |o.areaForm (B -ᵥ A) (C -ᵥ A)| =
      ‖B -ᵥ A‖ ^ 2 * (r / s) + ⟪C -ᵥ A, B -ᵥ A⟫ := by
  have ha : o.areaForm (X -ᵥ A) (B -ᵥ A) = -(s * o.areaForm (B -ᵥ A) (C -ᵥ A)) := by
    rw [hX, map_add, map_smul, map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, o.areaForm_apply_self, smul_eq_mul,
      mul_zero, zero_add]
    rw [o.areaForm_swap (C -ᵥ A) (B -ᵥ A), mul_neg]
  obtain ⟨hp, h⟩ := sin_pos_and_cot_mul_area o (ha ▸ neg_ne_zero.mpr (mul_ne_zero hs.ne' harea))
  refine ⟨hp, ?_⟩
  change Real.cos (∠ X A B) / Real.sin (∠ X A B) *
      |o.areaForm (X -ᵥ A) (B -ᵥ A)| = _ at h
  rw [ha, abs_neg, abs_mul, abs_of_pos hs, hX, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  apply (mul_left_cancel₀ hs.ne')
  rw [mul_add]
  have hcalc : s * (‖B -ᵥ A‖ ^ 2 * (r / s)) = r * ‖B -ᵥ A‖ ^ 2 := by
    field_simp
  rw [hcalc, ← h]
  ring

private lemma cycle_coordinates {A B C X : P} {x y z : ℝ} (h : x + y + z = 1)
    (hX : X -ᵥ A = y • (B -ᵥ A) + z • (C -ᵥ A)) :
    X -ᵥ B = z • (C -ᵥ B) + x • (A -ᵥ B) ∧
    X -ᵥ C = x • (A -ᵥ C) + y • (B -ᵥ C) := by
  have hx : x = 1 - y - z := by linarith
  constructor
  · rw [← vsub_sub_vsub_cancel_right X B A, hX, ← vsub_sub_vsub_cancel_right C B A,
      ← neg_vsub_eq_vsub_rev B A, hx]
    module
  · rw [← vsub_sub_vsub_cancel_right X C A, hX, ← vsub_sub_vsub_cancel_right B C A,
      ← neg_vsub_eq_vsub_rev C A, hx]
    module

private lemma cycle_area [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))
    (A B C : P) :
    o.areaForm (C -ᵥ B) (A -ᵥ B) = o.areaForm (B -ᵥ A) (C -ᵥ A) ∧
    o.areaForm (A -ᵥ C) (B -ᵥ C) = o.areaForm (B -ᵥ A) (C -ᵥ A) := by
  constructor
  · rw [← vsub_sub_vsub_cancel_right C B A, ← neg_vsub_eq_vsub_rev B A]
    simp only [map_sub, map_neg, LinearMap.sub_apply, o.areaForm_apply_self, sub_zero,
      o.areaForm_swap (C -ᵥ A) (B -ᵥ A), neg_neg]
  · rw [← vsub_sub_vsub_cancel_right B C A, ← neg_vsub_eq_vsub_rev C A]
    simp only [map_sub, map_neg, LinearMap.neg_apply, o.areaForm_apply_self, neg_zero,
      sub_zero, o.areaForm_swap (C -ᵥ A) (B -ᵥ A), neg_neg]

private lemma nonzero_area [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    o.areaForm (B -ᵥ A) (C -ᵥ A) ≠ 0 := by
  have hn : ¬ Collinear ℝ ({B, A, C} : Set P) := by
    rw [Set.insert_comm]
    exact affineIndependent_iff_not_collinear_set.mp h
  have hne := not_or.mp (mt collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mpr hn)
  have hne' := not_or.mp hne.2
  have hs : Real.sin (∠ B A C) ≠ 0 :=
    mt sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi.mp hne'.2
  have hx := mul_ne_zero (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hne.1))
    (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hne'.1))
  exact abs_ne_zero.mp ((sin_angle_times_norms o (B -ᵥ A) (C -ᵥ A)) ▸ mul_ne_zero hs hx)

private lemma vertex_dot (A B C : P) :
    ⟪C -ᵥ A, B -ᵥ A⟫ = (dist C A ^ 2 + dist B A ^ 2 - dist C B ^ 2) / 2 := by
  have h := norm_sub_sq_real (C -ᵥ A) (B -ᵥ A)
  rw [vsub_sub_vsub_cancel_right] at h
  simp only [← dist_eq_norm_vsub V] at h
  linarith

private lemma normalize_weights {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : x + y + z = 1)
    (hy : c * y = a * z) (hz : a * z = b * x) :
    x = a * c / (a * c + a * b + b * c) ∧ y = a * b / (a * c + a * b + b * c) ∧
    z = b * c / (a * c + a * b + b * c) := by
  let T := a * c + a * b + b * c
  have hT : 0 < T := by dsimp only [T]; positivity
  have hx : x * T = a * c := by
    dsimp only [T]
    linear_combination a * c * hs - a * hy - (a + c) * hz
  have hz' : z * T = b * c := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination T * hz + b * hx
  have hy' : y * T = a * b := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination T * hy + a * hz'
  exact ⟨(eq_div_iff hT.ne').mpr hx, (eq_div_iff hT.ne').mpr hy', (eq_div_iff hT.ne').mpr hz'⟩

private noncomputable def cot (θ : ℝ) : ℝ := Real.cos θ / Real.sin θ

private lemma cyclic_cotangent_data [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) {A B C X : P} {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hS : x + y + z = 1)
    (hX : X -ᵥ A = y • (B -ᵥ A) + z • (C -ᵥ A))
    (harea : o.areaForm (B -ᵥ A) (C -ᵥ A) ≠ 0) :
    let D := |o.areaForm (B -ᵥ A) (C -ᵥ A)|
    let a := dist C B ^ 2
    let b := dist A C ^ 2
    let c := dist B A ^ 2
    (0 < Real.sin (∠ X A B) ∧ 0 < Real.sin (∠ X B C) ∧ 0 < Real.sin (∠ X C A)) ∧
    cot (∠ X A B) * D = c * (y / z) + (b + c - a) / 2 ∧
    cot (∠ X B C) * D = a * (z / x) + (c + a - b) / 2 ∧
    cot (∠ X C A) * D = b * (x / y) + (a + b - c) / 2 := by
  have ⟨hXB, hXC⟩ := cycle_coordinates hS hX
  have ⟨hAB, hAC⟩ := cycle_area o A B C
  have ⟨pA, hA⟩ := vertex_cotangent o hz harea hX
  have ⟨pB, hB⟩ := vertex_cotangent o hx (hAB ▸ harea) hXB
  have ⟨pC, hC⟩ := vertex_cotangent o hy (hAC ▸ harea) hXC
  refine ⟨⟨pA, pB, pC⟩, ?_, ?_, ?_⟩
  · rw [cot, hA, vertex_dot, ← dist_eq_norm_vsub V, dist_comm C A]
  · rw [cot, ← hAB, hB, vertex_dot, ← dist_eq_norm_vsub V, dist_comm A B, dist_comm A C]
  · rw [cot, ← hAC, hC, vertex_dot, ← dist_eq_norm_vsub V, dist_comm B C, dist_comm B A]

private lemma corner_cotangent [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) {A B C : P}
    (harea : o.areaForm (B -ᵥ A) (C -ᵥ A) ≠ 0) :
    cot (∠ C A B) * |o.areaForm (B -ᵥ A) (C -ᵥ A)| =
      (dist C A ^ 2 + dist B A ^ 2 - dist C B ^ 2) / 2 := by
  have hrev := o.areaForm_swap (C -ᵥ A) (B -ᵥ A)
  obtain ⟨_, h⟩ := sin_pos_and_cot_mul_area o (hrev ▸ neg_ne_zero.mpr harea)
  change cot (∠ C A B) * |o.areaForm (C -ᵥ A) (B -ᵥ A)| = _ at h
  rwa [hrev, abs_neg, vertex_dot] at h

private lemma angle_eq_of_cot_eq (X A B Y C D : P) (hX : 0 < Real.sin (∠ X A B))
    (hY : 0 < Real.sin (∠ Y C D)) (h : cot (∠ X A B) = cot (∠ Y C D)) :
    ∠ X A B = ∠ Y C D := by
  exact Real.strictAntiOn_cos.injOn ⟨angle_nonneg X A B, angle_le_pi X A B⟩
    ⟨angle_nonneg Y C D, angle_le_pi Y C D⟩ (positive_sin_of_cotangent_eq hX hY h)

private lemma ordered_brocard [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))
    {A B C : P} (hABC : AffineIndependent ℝ ![A, B, C]) :
    let a := dist C B ^ 2
    let b := dist A C ^ 2
    let c := dist B A ^ 2
    let N := a * c + a * b + b * c
    let x := a * c / N
    let y := a * b / N
    let z := b * c / N
    let K := (y • (B -ᵥ A) + z • (C -ᵥ A)) +ᵥ A
    (0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1) ∧
    0 < Real.sin (∠ K A B) ∧ ∠ K A B = ∠ K B C ∧ ∠ K B C = ∠ K C A ∧
    cot (∠ K A B) = cot (∠ C A B) + cot (∠ A B C) + cot (∠ B C A) ∧
    ∀ (W : P) (r s t : ℝ), 0 < r → 0 < s → 0 < t → r + s + t = 1 →
      W -ᵥ A = s • (B -ᵥ A) + t • (C -ᵥ A) →
      ∠ W A B = ∠ W B C → ∠ W B C = ∠ W C A → W = K := by
  let a := dist C B ^ 2
  let b := dist A C ^ 2
  let c := dist B A ^ 2
  let N := a * c + a * b + b * c
  let x := a * c / N
  let y := a * b / N
  let z := b * c / N
  let K : P := (y • (B -ᵥ A) + z • (C -ᵥ A)) +ᵥ A
  have ha0 := hABC.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
  have hb0 := hABC.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hc0 := hABC.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
  have ha : 0 < a := pow_pos (dist_pos.mpr (by simpa using ha0)) 2
  have hb : 0 < b := pow_pos (dist_pos.mpr (by simpa using hb0)) 2
  have hc : 0 < c := pow_pos (dist_pos.mpr (by simpa using hc0)) 2
  have hN : 0 < N := by dsimp only [N]; positivity
  have hx : 0 < x := div_pos (mul_pos ha hc) hN
  have hy : 0 < y := div_pos (mul_pos ha hb) hN
  have hz : 0 < z := div_pos (mul_pos hb hc) hN
  have hS : x + y + z = 1 := by
    dsimp only [x, y, z, N]
    field_simp [hN.ne']
  have hK : K -ᵥ A = y • (B -ᵥ A) + z • (C -ᵥ A) := by simp [K]
  have harea := nonzero_area o hABC
  let D := |o.areaForm (B -ᵥ A) (C -ᵥ A)|
  have hD : 0 < D := abs_pos.mpr harea
  obtain ⟨⟨qA, qB, qC⟩, hA, hB, hC⟩ := cyclic_cotangent_data o hx hy hz hS hK harea
  change cot (∠ K A B) * D = c * (y / z) + (b + c - a) / 2 at hA
  change cot (∠ K B C) * D = a * (z / x) + (c + a - b) / 2 at hB
  change cot (∠ K C A) * D = b * (x / y) + (a + b - c) / 2 at hC
  have rA : c * (y / z) = a := by
    dsimp only [y, z]
    field_simp [hb.ne', hc.ne', hN.ne']
  have rB : a * (z / x) = b := by
    dsimp only [z, x]
    field_simp [ha.ne', hc.ne', hN.ne']
  have rC : b * (x / y) = c := by
    dsimp only [x, y]
    field_simp [ha.ne', hb.ne', hN.ne']
  have h1 : cot (∠ K A B) = cot (∠ K B C) :=
    mul_right_cancel₀ hD.ne' (by linarith only [hA, hB, rA, rB])
  have h2 : cot (∠ K B C) = cot (∠ K C A) :=
    mul_right_cancel₀ hD.ne' (by linarith only [hB, hC, rB, rC])
  refine ⟨⟨hx, hy, hz, hS⟩, qA, angle_eq_of_cot_eq K A B K B C qA qB h1,
    angle_eq_of_cot_eq K B C K C A qB qC h2, ?_, ?_⟩
  · have ⟨oB, oC⟩ := cycle_area o A B C
    have tA := corner_cotangent o harea
    have tB := corner_cotangent o (oB ▸ harea)
    have tC := corner_cotangent o (oC ▸ harea)
    rw [dist_comm C A] at tA
    rw [oB, dist_comm A B] at tB
    rw [oC, dist_comm B C] at tC
    change cot (∠ C A B) * D = (b + c - a) / 2 at tA
    change cot (∠ A B C) * D = (c + a - b) / 2 at tB
    change cot (∠ B C A) * D = (a + b - c) / 2 at tC
    apply mul_right_cancel₀ hD.ne'
    rw [add_mul, add_mul]
    linarith only [hA, rA, tA, tB, tC]
  · intro W r s t hr hs ht hs' hW hWA hWB
    obtain ⟨_, wA, wB, wC⟩ := cyclic_cotangent_data o hr hs ht hs' hW harea
    let M := cot (∠ W A B) * D
    let dA := (b + c - a) / 2
    let dB := (c + a - b) / 2
    let dC := (a + b - c) / 2
    change M = c * (s / t) + dA at wA
    change cot (∠ W B C) * D = a * (t / r) + dB at wB
    change cot (∠ W C A) * D = b * (r / s) + dC at wC
    rw [← hWA] at wB
    rw [← hWB, ← hWA] at wC
    have w1 : M - dA = c * (s / t) := by linarith only [wA]
    have w2 : M - dB = a * (t / r) := by linarith only [wB]
    have w3 : M - dC = b * (r / s) := by linarith only [wC]
    have hab : dA + a = dB + b := by dsimp only [dA, dB]; ring
    have hac : dA + a = dC + c := by dsimp only [dA, dC]; ring
    have hw := common_cotangent ha hb hc hr hs ht w1 w2 w3 hab hac
    have hys : c * s = a * t := (div_eq_iff ht.ne').mp (by
      rw [mul_div_assoc]
      linarith only [w1, hw])
    have hzt : a * t = b * r := (div_eq_iff hr.ne').mp (by
      rw [mul_div_assoc]
      linarith only [w2, hw, hab])
    obtain ⟨_, hsx, htx⟩ := normalize_weights ha hb hc hs' hys hzt
    rw [← vsub_vadd W A, hW, hsx, htx]

private lemma equilateral_angle {A B C : P} (hne : B ≠ A)
    (hca : dist C A = dist B A) (hcb : dist C B = dist B A) : ∠ C A B = Real.pi / 3 := by
  have hp : 0 < dist B A := dist_pos.mpr hne
  have hd := vertex_dot A B C
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm (C -ᵥ A) (B -ᵥ A)
  change Real.cos (∠ C A B) * (‖C -ᵥ A‖ * ‖B -ᵥ A‖) = _ at hc
  simp only [← dist_eq_norm_vsub V] at hc
  rw [hca] at hc
  rw [hca, hcb] at hd
  have hcos : Real.cos (∠ C A B) = 1 / 2 :=
    mul_right_cancel₀ (mul_pos hp hp).ne' (by nlinarith only [hc, hd])
  exact Real.strictAntiOn_cos.injOn ⟨angle_nonneg C A B, angle_le_pi C A B⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (hcos.trans Real.cos_pi_div_three.symm)

private lemma equilateral_brocard_angle {A B C X : P} (hABC : AffineIndependent ℝ ![A, B, C])
    (h1 : dist C B = dist A C) (h2 : dist A C = dist B A)
    (hs : 0 < Real.sin (∠ X A B))
    (h : cot (∠ X A B) = cot (∠ C A B) + cot (∠ A B C) + cot (∠ B C A)) :
    ∠ X A B = Real.pi / 6 := by
  have nA : B ≠ A := by simpa using hABC.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
  have nB : C ≠ B := by simpa using hABC.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
  have nC : A ≠ C := by simpa using hABC.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have eA := equilateral_angle nA ((dist_comm C A).trans h2) (h1.trans h2)
  have eB := equilateral_angle nB ((dist_comm A B).trans (h1.trans h2).symm) h1.symm
  have eC := equilateral_angle nC ((dist_comm B C).trans h1) h2.symm
  have hcot : cot (∠ X A B) = cot (Real.pi / 6) := by
    rw [h, eA, eB, eC, cot, cot, Real.cos_pi_div_three, Real.sin_pi_div_three,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    have q : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hp : 0 < Real.sqrt 3 := by positivity
    field_simp [hp.ne']
    nlinarith
  have hs₆ : 0 < Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
  exact Real.strictAntiOn_cos.injOn ⟨angle_nonneg X A B, angle_le_pi X A B⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (positive_sin_of_cotangent_eq hs hs₆ hcot)

private noncomputable def firstBrocard (A B C : P) : P :=
  let a := dist C B ^ 2
  let b := dist A C ^ 2
  let c := dist B A ^ 2
  let N := a * c + a * b + b * c
  ((a * b / N) • (B -ᵥ A) + (b * c / N) • (C -ᵥ A)) +ᵥ A

private def triangleInterior (A B C X : P) : Prop :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧
    X -ᵥ A = y • (B -ᵥ A) + z • (C -ᵥ A)

private lemma triangleInterior_swap (A B C X : P) :
    triangleInterior A B C X ↔ triangleInterior A C B X := by
  constructor <;> rintro ⟨x, y, z, hx, hy, hz, hs, hX⟩ <;>
    exact ⟨x, z, y, hx, hz, hy, by linarith, hX.trans (add_comm _ _)⟩

private lemma firstBrocard_eq_centroid {A B C : P} (hne : B ≠ A)
    (h₁ : dist C B = dist A C) (h₂ : dist A C = dist B A) :
    firstBrocard A B C = ((1 / 3 : ℝ) • (B -ᵥ A) + (1 / 3 : ℝ) • (C -ᵥ A)) +ᵥ A := by
  let c := dist B A ^ 2
  have hc : 0 < c := pow_pos (dist_pos.mpr hne) 2
  have hc' : 0 < c * c + c * c + c * c := by positivity
  have ht : c * c / (c * c + c * c + c * c) = 1 / 3 := by
    apply (div_eq_iff hc'.ne').mpr
    ring
  unfold firstBrocard
  dsimp only
  rw [h₁, h₂, ht]

/-- **The Brocard points and angle.** In any two-dimensional real Euclidean affine space,
let `A, B, C` be affinely independent. There is a unique interior point `K` with
`∠ K A B = ∠ K B C = ∠ K C A`, and a unique interior point `L` with
`∠ L A C = ∠ L C B = ∠ L B A`. Here interior means that all three barycentric weights
are strictly positive.

Their common angle has cotangent equal to the sum of the cotangents of the three angles of
`ABC`. If `ABC` is equilateral, both points are the centroid and the angle is `π / 6`. -/
lemma exists_brocard_points (hdim : Module.finrank ℝ V = 2) (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    let inside : P → Prop := fun X ↦ ∃ x y z : ℝ,
      0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧ X -ᵥ A = y • (B -ᵥ A) + z • (C -ᵥ A)
    let cotangent : ℝ → ℝ := fun θ ↦ Real.cos θ / Real.sin θ
    ∃ K L : P,
      (inside K ∧ ∠ K A B = ∠ K B C ∧ ∠ K B C = ∠ K C A ∧
        ∀ X, inside X → ∠ X A B = ∠ X B C → ∠ X B C = ∠ X C A → X = K) ∧
      (inside L ∧ ∠ L A C = ∠ L C B ∧ ∠ L C B = ∠ L B A ∧
        ∀ X, inside X → ∠ X A C = ∠ X C B → ∠ X C B = ∠ X B A → X = L) ∧
      ∠ L A C = ∠ K A B ∧
      cotangent (∠ K A B) =
        cotangent (∠ C A B) + cotangent (∠ A B C) + cotangent (∠ B C A) ∧
      (dist C B = dist A C → dist A C = dist B A →
        K = L ∧ K = ((1 / 3 : ℝ) • (B -ᵥ A) + (1 / 3 : ℝ) • (C -ᵥ A)) +ᵥ A ∧
        ∠ K A B = Real.pi / 6) := by
  let inst2 : Fact (Module.finrank ℝ V = 2) := ⟨hdim⟩
  let instFD : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let o : Orientation ℝ V (Fin 2) := e.toBasis.orientation
  have hACB : AffineIndependent ℝ ![A, C, B] := by
    rw [affineIndependent_iff_not_collinear_set, Set.pair_comm C B]
    exact affineIndependent_iff_not_collinear_set.mp hABC
  let K := firstBrocard A B C
  let L := firstBrocard A C B
  obtain ⟨⟨hx, hy, hz, hsum⟩, hkSin, hk₁, hk₂, hkCot, hkUnique⟩ := ordered_brocard o hABC
  obtain ⟨⟨hx', hy', hz', hsum'⟩, hlSin, hl₁, hl₂, hlCot, hlUnique⟩ := ordered_brocard o hACB
  have hKI : triangleInterior A B C K := ⟨_, _, _, hx, hy, hz, hsum, by simp [K, firstBrocard]⟩
  have hLI : triangleInterior A C B L := ⟨_, _, _, hx', hy', hz', hsum', by simp [L, firstBrocard]⟩
  change cot (∠ K A B) = _ at hkCot
  change cot (∠ L A C) = _ at hlCot
  rw [angle_comm B A C, angle_comm A C B, angle_comm C B A] at hlCot
  have hcot : cot (∠ L A C) = cot (∠ K A B) := by linarith only [hkCot, hlCot]
  refine ⟨K, L, ⟨hKI, hk₁, hk₂, ?_⟩, ⟨(triangleInterior_swap A B C L).mpr hLI, hl₁, hl₂, ?_⟩,
    angle_eq_of_cot_eq L A C K A B hlSin hkSin hcot, hkCot, ?_⟩
  · rintro X ⟨x, y, z, hx, hy, hz, hs, hX⟩ h1 h2
    exact hkUnique X x y z hx hy hz hs hX h1 h2
  · intro X hi h1 h2
    obtain ⟨x, y, z, hx, hy, hz, hs, hX⟩ := (triangleInterior_swap A B C X).mp hi
    exact hlUnique X x y z hx hy hz hs hX h1 h2
  · intro h1 h2
    have nA : B ≠ A := by simpa using hABC.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
    have nC : C ≠ A := by simpa using hABC.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
    have gK := firstBrocard_eq_centroid nA h1 h2
    have gL := firstBrocard_eq_centroid nC ((dist_comm B C).trans (h1.trans (h2.trans
      (dist_comm B A)))) ((dist_comm A B).trans (h2.symm.trans (dist_comm A C)))
    exact ⟨gK.trans ((congrArg (fun v : V ↦ v +ᵥ A) (add_comm _ _)).trans gL.symm), gK,
      equilateral_brocard_angle hABC h1 h2 hkSin hkCot⟩

end EuclideanGeometry
