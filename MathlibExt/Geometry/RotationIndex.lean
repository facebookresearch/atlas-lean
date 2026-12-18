/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.Analysis.SpecialFunctions.Elliptic.ArgumentPrincipleSteps

/-!
# The rotation index of a simple closed plane curve

Let `z : ℝ → ℂ` be a regular `C¹` curve that is `L`-periodic and injective on `[0, L)`, and let `α`
be a continuous angle of its velocity, `z'(t) = ‖z'(t)‖ exp (i α(t))`
(`MathlibExt.Geometry.RotationIndex.IsSimpleClosedCurve`). Then the rotation index is `±1`:
`α (t + L) - α t` is `2π` for every `t` or `-2π` for every `t`
(`MathlibExt.Geometry.RotationIndex.angle_add_period_sub`).

## Proof

Hopf's argument, as in `MathlibExt.Geometry.HopfUmlaufsatz`, which uses the two winding
statements below and fixes the sign by the signed area.

* **Hopf's secant map.** For a base point `b`, the direction of `z t - z s` on the triangle
  `b ≤ s ≤ t ≤ b + L`, extended by `z' s` on the diagonal and by `-z' b` at the corner
  `(b, b + L)`, is continuous and lifts to an angle. Along the diagonal the lift is `α`, and the
  two other edges carry antipodal directions, so seen from any point of the curve, the rest of
  the curve turns by half the turning `α (b + L) - α b` of the tangent.
* **Winding numbers off the curve.** For `p` off the curve and a point `z t₁` of the curve
  closest to `p`, the directions of `z t - p` and `z t - z t₁` are never opposite, so the angle
  of `z t - p` turns by `(α L - α 0) / 2 ± π` over a period
  (`MathlibExt.Geometry.RotationIndex.IsSimpleClosedCurve.sweep_eq`). Far from the curve it does
  not turn at all (`MathlibExt.Geometry.RotationIndex.IsSimpleClosedCurve.sweep_eq_zero_of_far`),
  so `α L - α 0 = ∓2π`.

## References

* H. Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven*, Compositio Math. 2 (1935).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Geometry.RotationIndex

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

section Proof

variable {z : ℝ → ℂ} {L : ℝ} {α : ℝ → ℝ}

/-! ### Angles -/

/-- A continuous function on `[a, b]` that never takes a value in `π + 2πℤ` stays in one band
`((2m - 1)π, (2m + 1)π)`. -/
private theorem band {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Icc a b, ∀ m : ℤ, f x ≠ (2 * m + 1) * π) :
    ∃ m : ℤ, ∀ x ∈ Icc a b, (2 * m - 1) * π < f x ∧ f x < (2 * m + 1) * π := by
  set m : ℤ := ⌊(f a + π) / (2 * π)⌋
  refine ⟨m, ?_⟩
  have hπ := Real.pi_pos
  have h1 : (m : ℝ) ≤ (f a + π) / (2 * π) := Int.floor_le _
  have h2 : (f a + π) / (2 * π) < m + 1 := Int.lt_floor_add_one _
  have hlo : (2 * m - 1) * π ≤ f a := by
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  have hhi : f a < (2 * m + 1) * π := by
    rw [div_lt_iff₀ (by positivity)] at h2; nlinarith
  have hlo' : (2 * m - 1) * π < f a := by
    refine lt_of_le_of_ne hlo fun h => hne a ⟨le_rfl, hab⟩ (m - 1) ?_
    rw [← h]; push_cast; ring
  intro x hx
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  constructor
  · by_contra h
    push Not at h
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' hx.1 (hf.mono hsub) ⟨h, hlo'.le⟩
    exact hne y (hsub hy) (m - 1) (by rw [hfy]; push_cast; ring)
  · by_contra h
    push Not at h
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hx.1 (hf.mono hsub) ⟨hhi.le, h⟩
    exact hne y (hsub hy) m hfy

private theorem circleExp_pi : Circle.exp π = -1 := by
  ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- `Circle.exp x = -1` exactly when `x ∈ π + 2πℤ`. -/
private theorem circleExp_eq_neg_one_iff {x : ℝ} :
    Circle.exp x = -1 ↔ ∃ m : ℤ, x = (2 * m + 1) * π := by
  rw [← circleExp_pi, Circle.exp_eq_exp]
  constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨m, by rw [hm]; ring⟩

/-- If a continuous function on `[a, b]` never has `Circle.exp` equal to `-1`, its total change
is less than `2π` in absolute value. -/
private theorem abs_sub_lt_two_pi {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Icc a b, Circle.exp (f x) ≠ -1) : |f b - f a| < 2 * π := by
  obtain ⟨m, hm⟩ := band hab hf fun x hx m h => hne x hx (circleExp_eq_neg_one_iff.2 ⟨m, h⟩)
  have ha := hm a ⟨le_rfl, hab⟩
  have hb := hm b ⟨hab, le_rfl⟩
  rw [abs_lt]; constructor <;> nlinarith

/-- A continuous function starting at `0` whose `Circle.exp` never equals `-1` stays in
`(-π, π)`. -/
private theorem abs_lt_pi_of_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Icc a b, Circle.exp (f x) ≠ -1) (h0 : f a = 0) : |f b| < π := by
  obtain ⟨m, hm⟩ := band hab hf fun x hx m h => hne x hx (circleExp_eq_neg_one_iff.2 ⟨m, h⟩)
  have ha := hm a ⟨le_rfl, hab⟩
  have hb := hm b ⟨hab, le_rfl⟩
  rw [h0] at ha
  have hπ := Real.pi_pos
  have hm0 : m = 0 := by
    have h1 : (m : ℝ) < 1 / 2 := by nlinarith
    have h2 : (-1 / 2 : ℝ) < m := by nlinarith
    have : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    have : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
    omega
  subst hm0
  rw [abs_lt]; constructor <;> push_cast at hb <;> linarith [hb.1, hb.2]

/-- An element of `2πℤ` of absolute value less than `2π` vanishes. -/
private theorem eq_zero_of_circleExp_eq_one {x : ℝ} (h : Circle.exp x = 1) (hx : |x| < 2 * π) :
    x = 0 := by
  rw [← Circle.exp_zero, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  rw [zero_add] at hm
  subst hm
  have hπ := Real.pi_pos
  rw [abs_lt] at hx
  have h1 : (m : ℝ) < 1 := by nlinarith
  have h2 : (-1 : ℝ) < m := by nlinarith
  have : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : -1 < m := by exact_mod_cast h2
    omega
  simp [this]

/-- An element of `π + 2πℤ` of absolute value less than `2π` is `π` or `-π`. -/
private theorem eq_pi_or_of_circleExp_eq_neg_one {x : ℝ} (h : Circle.exp x = -1)
    (hx : |x| < 2 * π) :
    x = π ∨ x = -π := by
  obtain ⟨m, hm⟩ := circleExp_eq_neg_one_iff.1 h
  subst hm
  have hπ := Real.pi_pos
  rw [abs_lt] at hx
  have h1 : (m : ℝ) < 1 / 2 := by nlinarith
  have h2 : (-3 / 2 : ℝ) < m := by nlinarith
  have : m = 0 ∨ m = -1 := by
    have : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    have : -2 < m := by exact_mod_cast (show (-2 : ℝ) < m by linarith)
    omega
  rcases this with rfl | rfl
  · left; simp
  · right; push_cast; ring

/-! ### Normalization to the circle -/

/-- The unit vector `w / ‖w‖` as an element of the circle (junk `1` at `0`). -/
private noncomputable def toCircle (w : ℂ) : Circle :=
  if hw : w = 0 then 1 else
    ⟨w / (‖w‖ : ℂ), by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]⟩

private theorem coe_toCircle {w : ℂ} (hw : w ≠ 0) : (toCircle w : ℂ) = w / (‖w‖ : ℂ) := by
  simp [toCircle, hw]

private theorem toCircle_smul {w : ℂ} {κ : ℝ} (hκ : 0 < κ) : toCircle (κ • w) = toCircle w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hκw : κ • w ≠ 0 := smul_ne_zero hκ.ne' hw
  ext
  have h1 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have h2 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hw)
  rw [coe_toCircle hκw, coe_toCircle hw, norm_smul, Real.norm_of_nonneg hκ.le, Complex.real_smul]
  push_cast
  field_simp

private theorem toCircle_neg {w : ℂ} (hw : w ≠ 0) : toCircle (-w) = -toCircle w := by
  ext
  rw [Circle.coe_neg, coe_toCircle (neg_ne_zero.2 hw), coe_toCircle hw, norm_neg, neg_div]

private theorem continuousAt_toCircle {w : ℂ} (hw : w ≠ 0) : ContinuousAt toCircle w := by
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
  have h : ∀ᶠ v in 𝓝 w, v ≠ 0 := isOpen_ne.mem_nhds hw
  have hc : ContinuousAt (fun v : ℂ => v / (‖v‖ : ℂ)) w :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by exact_mod_cast norm_ne_zero_iff.2 hw)
  refine hc.congr ?_
  filter_upwards [h] with v hv
  exact (coe_toCircle hv).symm

/-! ### Hopf's secant lift -/

private theorem ne_of_lt_period (hL : 0 < L) (hper : Function.Periodic z L)
    (hinj : InjOn z (Ico 0 L))
    {s t : ℝ} (h1 : 0 < t - s) (h2 : t - s < L) : z t ≠ z s := by
  intro h
  obtain ⟨a, ha⟩ := (existsUnique_sub_zsmul_mem_Ico hL s 0).exists
  obtain ⟨b, hb⟩ := (existsUnique_sub_zsmul_mem_Ico hL t 0).exists
  rw [zero_add] at ha hb
  have heq : t - b • L = s - a • L := hinj hb ha (by rw [hper.sub_zsmul_eq, hper.sub_zsmul_eq, h])
  have hdiff : t - s = ((b - a : ℤ) : ℝ) * L := by
    push_cast
    simp only [zsmul_eq_mul] at heq
    linarith
  set n : ℤ := b - a
  rw [hdiff] at h1 h2
  have hn1 : (0 : ℝ) < n := pos_of_mul_pos_left h1 hL.le
  have hn2 : (n : ℝ) < 1 := by nlinarith
  have : 0 < n := by exact_mod_cast hn1
  have : n < 1 := by exact_mod_cast hn2
  omega

/-- The slope `(z t - z s) / (t - s)` written as an average of the derivative, so that it is
jointly continuous and equals `z' s` on the diagonal. -/
private noncomputable def slopeFn (z : ℝ → ℂ) (s t : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..1, deriv z (s + τ * (t - s))

private theorem continuous_slopeFn (hz' : Continuous (deriv z)) :
    Continuous fun p : ℝ × ℝ => slopeFn z p.1 p.2 := by
  unfold slopeFn
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (τ : ℝ) => deriv z (p.1 + τ * (p.2 - p.1)))
    (hz'.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2 * (q.1.2 - q.1.1)))
    0 1

private theorem slopeFn_self (s : ℝ) : slopeFn z s s = deriv z s := by simp [slopeFn]

private theorem sub_eq_smul_slopeFn (hz : Differentiable ℝ z) (hz' : Continuous (deriv z))
    (s t : ℝ) :
    z t - z s = (t - s) • slopeFn z s t := by
  rcases eq_or_ne t s with rfl | hts
  · simp
  have hc : t - s ≠ 0 := sub_ne_zero.mpr hts
  have h1 := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (fun u => deriv z u) hc s
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h1
  have h2 : ∫ u in s..t, deriv z u = z t - z s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hz x).hasDerivAt)
      (hz'.intervalIntegrable _ _)
  unfold slopeFn
  have h3 : (fun τ => deriv z (s + τ * (t - s))) = fun τ => deriv z ((t - s) * τ + s) := by
    ext τ; ring_nf
  rw [h3, h1, h2, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Hopf's secant vector on the square `[0,1]²`, a parametrization of the triangle
`b ≤ s ≤ t ≤ b + L` by `s = b + L a c`, `t = b + L a`: a positive multiple of `z t - z s` off the
diagonal and the corner, `z' s` on the diagonal and `-z' b` at the corner. -/
private noncomputable def secantVec (z : ℝ → ℂ) (L b a c : ℝ) : ℂ :=
  (1 - a * (1 - c)) • slopeFn z (b + L * a * c) (b + L * a) +
    (a * (1 - c)) • -slopeFn z (b + L * a) (b + L * a * c + L)

private theorem continuous_secantVec (hz' : Continuous (deriv z)) (L b : ℝ) :
    Continuous fun p : ℝ × ℝ => secantVec z L b p.1 p.2 := by
  have h := continuous_slopeFn hz'
  unfold secantVec
  have c1 : Continuous fun p : ℝ × ℝ => slopeFn z (b + L * p.1 * p.2) (b + L * p.1) :=
    h.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (b + L * p.1 * p.2, b + L * p.1))
  have c2 : Continuous fun p : ℝ × ℝ => slopeFn z (b + L * p.1) (b + L * p.1 * p.2 + L) :=
    h.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (b + L * p.1, b + L * p.1 * p.2 + L))
  exact ((continuous_const.sub (continuous_fst.mul (continuous_const.sub continuous_snd))).smul
    c1).add ((continuous_fst.mul (continuous_const.sub continuous_snd)).smul c2.neg)

private theorem secantVec_of_eq_zero {b a c : ℝ} (h : a * (1 - c) = 0) :
    secantVec z L b a c = deriv z (b + L * a * c) := by
  have ht : b + L * a = b + L * a * c := by linear_combination L * h
  simp only [secantVec, h, sub_zero, one_smul, zero_smul, add_zero]
  rw [ht, slopeFn_self]

private theorem secantVec_one_zero (b : ℝ) : secantVec z L b 1 0 = -deriv z (b + L) := by
  simp [secantVec, slopeFn_self]

private theorem secantVec_eq_smul (hz : Differentiable ℝ z) (hz' : Continuous (deriv z))
    (hper : Function.Periodic z L) (hL : 0 < L) {b a c : ℝ} (h0 : 0 < a * (1 - c))
    (h1 : a * (1 - c) < 1) :
    ∃ κ : ℝ, 0 < κ ∧ secantVec z L b a c = κ • (z (b + L * a) - z (b + L * a * c)) := by
  set θ := a * (1 - c) with hθ
  set s := b + L * a * c
  set t := b + L * a
  have hts : t - s = L * θ := by simp only [t, s, θ]; ring
  have hst : s + L - t = L * (1 - θ) := by simp only [t, s, θ]; ring
  have hpos1 : 0 < L * θ := mul_pos hL h0
  have hpos2 : 0 < L * (1 - θ) := mul_pos hL (by linarith)
  have e1 := sub_eq_smul_slopeFn hz hz' s t
  have e2 := sub_eq_smul_slopeFn hz hz' t (s + L)
  rw [hts] at e1
  rw [hst, hper s] at e2
  have f1 : slopeFn z s t = (L * θ)⁻¹ • (z t - z s) := by
    rw [e1, smul_smul, inv_mul_cancel₀ hpos1.ne', one_smul]
  have f2 : slopeFn z t (s + L) = (L * (1 - θ))⁻¹ • (z s - z t) := by
    rw [e2, smul_smul, inv_mul_cancel₀ hpos2.ne', one_smul]
  refine ⟨(1 - θ) * (L * θ)⁻¹ + θ * (L * (1 - θ))⁻¹, by positivity, ?_⟩
  simp only [secantVec]
  rw [f1, f2, ← hθ, ← neg_sub (z t) (z s)]
  simp only [smul_neg, neg_neg, smul_smul, add_smul]

/-- **Simple closed regular curve with a continuous angle.** A curve
$z \colon \mathbb{R} \to \mathbb{C}$ with period $L > 0$ and a function
$\alpha \colon \mathbb{R} \to \mathbb{R}$ form a simple closed regular curve with a continuous
angle when $z$ is differentiable with continuous derivative, $L$-periodic and injective on
$[0, L)$, $z'$ never vanishes, and $\alpha$ is a continuous angle of the velocity:
$z'(t) = \lVert z'(t) \rVert e^{i \alpha(t)}$ for every $t$. -/
structure IsSimpleClosedCurve (z : ℝ → ℂ) (L : ℝ) (α : ℝ → ℝ) : Prop where
  /-- **Positive period.** The period $L$ is positive. -/
  pos : 0 < L
  /-- **Differentiability.** The curve is differentiable. -/
  diff : Differentiable ℝ z
  /-- **Continuous velocity.** The derivative of the curve is continuous. -/
  cont_deriv : Continuous (deriv z)
  /-- **Periodicity.** The curve is $L$-periodic. -/
  periodic : Function.Periodic z L
  /-- **Simplicity.** The curve is injective on $[0, L)$. -/
  inj : InjOn z (Ico 0 L)
  /-- **Continuous angle.** The angle $\alpha$ is continuous. -/
  cont : Continuous α
  /-- **Regularity.** The derivative of the curve never vanishes. -/
  deriv_ne : ∀ t, deriv z t ≠ 0
  /-- **Angle of the velocity.** For every $t$, $z'(t) = \lVert z'(t) \rVert e^{i \alpha(t)}$. -/
  deriv_eq : ∀ t, deriv z t = ((‖deriv z t‖ : ℝ) : ℂ) * exp (α t * I)

private theorem IsSimpleClosedCurve.deriv_ne_zero (h : IsSimpleClosedCurve z L α) (t : ℝ) :
    deriv z t ≠ 0 :=
  h.deriv_ne t

private theorem IsSimpleClosedCurve.toCircle_deriv (h : IsSimpleClosedCurve z L α) (t : ℝ) :
    toCircle (deriv z t) = Circle.exp (α t) := by
  ext
  have hn : ((‖deriv z t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h.deriv_ne t)
  rw [coe_toCircle (h.deriv_ne t), Circle.coe_exp]
  nth_rewrite 1 [h.deriv_eq t]
  field_simp

private theorem IsSimpleClosedCurve.secantVec_ne_zero (h : IsSimpleClosedCurve z L α) (b : ℝ)
    {a c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) : secantVec z L b a c ≠ 0 := by
  have hθ0 : 0 ≤ a * (1 - c) := mul_nonneg ha.1 (by linarith [hc.2])
  have hθ1 : a * (1 - c) ≤ 1 := by nlinarith [ha.1, ha.2, hc.1, hc.2]
  rcases hθ0.eq_or_lt with h0 | h0
  · rw [secantVec_of_eq_zero h0.symm]
    exact h.deriv_ne_zero _
  rcases hθ1.eq_or_lt with h1 | h1
  · have ha1 : a = 1 := by nlinarith [ha.1, ha.2, hc.1, hc.2]
    subst ha1
    have hc0 : c = 0 := by linarith
    subst hc0
    rw [secantVec_one_zero]
    exact neg_ne_zero.2 (h.deriv_ne_zero _)
  obtain ⟨κ, hκ, he⟩ := secantVec_eq_smul h.diff h.cont_deriv h.periodic h.pos (b := b) h0 h1
  rw [he]
  refine smul_ne_zero hκ.ne' (sub_ne_zero.2 ?_)
  have := mul_pos h.pos h0
  exact ne_of_lt_period h.pos h.periodic h.inj (by nlinarith) (by nlinarith)

/-- **Hopf's secant lift.** Along the edge `s = b` of the triangle `b ≤ s ≤ t ≤ b + L`, the
secant direction from `z b` (from `z' b` to `-z' b`) has a continuous lift whose total change
is half the total change `α (b + L) - α b` of the tangent angle. -/
private theorem IsSimpleClosedCurve.exists_secant_lift (h : IsSimpleClosedCurve z L α) (b : ℝ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧
      (∀ a ∈ Icc (0 : ℝ) 1, Circle.exp (φ a) = toCircle (secantVec z L b a 0)) ∧
      φ 1 - φ 0 = (α (b + L) - α b) / 2 := by
  let H : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p => toCircle (secantVec z L b p.1 p.2), by
      have hc : Continuous fun p : unitInterval × unitInterval => secantVec z L b p.1 p.2 :=
        (continuous_secantVec h.cont_deriv L b).comp
          (continuous_subtype_val.prodMap continuous_subtype_val)
      refine continuous_iff_continuousAt.2 fun p => ?_
      exact (continuousAt_toCircle (h.secantVec_ne_zero b p.1.2 p.2.2)).comp
        (f := fun p : unitInterval × unitInterval => secantVec z L b p.1 p.2) hc.continuousAt⟩
  have hH : ∀ p, H p = toCircle (secantVec z L b p.1 p.2) := fun _ => rfl
  have H0 : ∀ c, H (0, c) = Circle.exp (ContinuousMap.const unitInterval (α b) c) := by
    intro c
    rw [hH]
    simp only [ContinuousMap.const_apply, Set.Icc.coe_zero]
    rw [secantVec_of_eq_zero (by simp), h.toCircle_deriv]
    simp
  set Θ := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const _ (α b)) H0
  have hΘ : ∀ p, Circle.exp (Θ p) = H p := fun p =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ H0) p
  have hΘ0 : ∀ c, Θ (0, c) = α b := fun c =>
    Circle.isCoveringMap_exp.liftHomotopy_zero H _ H0 c
  have hdiag : ∀ a : unitInterval, Θ (a, 1) = α (b + L * a) := by
    have := Circle.isCoveringMap_exp.eq_of_comp_eq (A := unitInterval)
      (g₁ := fun a => Θ (a, 1)) (g₂ := fun a => α (b + L * a))
      (Θ.continuous.comp (continuous_id.prodMk continuous_const))
      (h.cont.comp (by fun_prop)) ?_ 0 ?_
    · exact fun a => congr_fun this a
    · ext1 a
      simp only [Function.comp_apply]
      rw [hΘ, hH]
      simp only [Set.Icc.coe_one]
      rw [secantVec_of_eq_zero (by simp), mul_one, h.toCircle_deriv]
    · simp [hΘ0]
  have hanti : ∀ c : unitInterval, H (1, c) = -H (c, 0) := by
    rintro ⟨c, hc0, hc1⟩
    rw [hH, hH]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
    rcases hc0.eq_or_lt with rfl | hc0'
    · rw [secantVec_one_zero, secantVec_of_eq_zero (by simp), toCircle_neg (h.deriv_ne_zero _),
        h.periodic.deriv b]
      simp
    rcases hc1.eq_or_lt with rfl | hc1'
    · rw [secantVec_of_eq_zero (by simp), secantVec_one_zero, toCircle_neg (h.deriv_ne_zero _),
        neg_neg]
      simp
    have hθ1 : 0 < (1 : ℝ) * (1 - c) := by linarith
    have hθ1' : (1 : ℝ) * (1 - c) < 1 := by linarith
    have hθ2 : 0 < c * (1 - 0) := by linarith
    have hθ2' : c * (1 - 0) < 1 := by linarith
    obtain ⟨κ₁, hκ₁, e₁⟩ := secantVec_eq_smul h.diff h.cont_deriv h.periodic h.pos (b := b) hθ1 hθ1'
    obtain ⟨κ₂, hκ₂, e₂⟩ := secantVec_eq_smul h.diff h.cont_deriv h.periodic h.pos (b := b) hθ2 hθ2'
    have hv : z (b + L * c) - z b ≠ 0 := by
      refine sub_ne_zero.2 (ne_of_lt_period h.pos h.periodic h.inj ?_ ?_)
      · have := mul_pos h.pos hc0'; linarith
      · have := mul_lt_mul_of_pos_left hc1' h.pos; linarith
    rw [e₁, e₂]
    rw [show z (b + L * 1) - z (b + L * 1 * c) = -(z (b + L * c) - z b) by
      simp only [mul_one]; rw [h.periodic b]; ring]
    rw [show b + L * c * 0 = b by ring, smul_neg, toCircle_neg (smul_ne_zero hκ₁.ne' hv),
      toCircle_smul hκ₁, toCircle_smul hκ₂]
  set κ := Θ (1, 0) - Θ (0, 0) with hκ
  have hκexp : Circle.exp κ = -1 := by
    rw [hκ, Circle.exp_sub, hΘ, hΘ, hanti 0, neg_div, div_self']
  have hedge : ∀ c : unitInterval, Θ (1, c) = Θ (c, 0) + κ := by
    have := Circle.isCoveringMap_exp.eq_of_comp_eq (A := unitInterval)
      (g₁ := fun c => Θ (1, c)) (g₂ := fun c => Θ (c, 0) + κ)
      (Θ.continuous.comp (continuous_const.prodMk continuous_id))
      ((Θ.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const) ?_ 0 ?_
    · exact fun c => congr_fun this c
    · ext1 c
      simp only [Function.comp_apply]
      rw [Circle.exp_add, hΘ, hΘ, hκexp, hanti c, mul_neg_one]
    · simp [κ]
  have h11 := hedge 1
  rw [hdiag 1] at h11
  refine ⟨fun a => Θ (Set.projIcc 0 1 zero_le_one a, 0), ?_, ?_, ?_⟩
  · exact Θ.continuous.comp (continuous_projIcc.prodMk continuous_const)
  · intro a ha
    simp only
    rw [Set.projIcc_of_mem _ ha, hΘ, hH]
    rfl
  · have e0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by
      rw [Set.projIcc_left]; rfl
    have e1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by
      rw [Set.projIcc_right]; rfl
    simp only [e0, e1]
    have := hΘ0 0
    simp only [Set.Icc.coe_one, mul_one] at h11
    rw [← hκ]
    linarith

/-! ### Winding numbers off the curve -/

private theorem toCircle_eq_exp_arg {w : ℂ} (hw : w ≠ 0) : toCircle w = Circle.exp (arg w) := by
  ext
  rw [coe_toCircle hw, Circle.coe_exp]
  have h := Complex.norm_mul_exp_arg_mul_I w
  have hn : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  rw [div_eq_iff hn, mul_comm, h]

private theorem toCircle_mul {w : ℂ} (hw : w ≠ 0) (u : Circle) :
    toCircle (w * u) = toCircle w * u := by
  have hwu : w * (u : ℂ) ≠ 0 := mul_ne_zero hw (by
    intro h; have := Circle.norm_coe u; rw [h] at this; simp at this)
  ext
  rw [Circle.coe_mul, coe_toCircle hwu, coe_toCircle hw, norm_mul, Circle.norm_coe, mul_one]
  ring

private theorem exp_logInt {p : ℂ} (hz : Differentiable ℝ z) (hz' : Continuous (deriv z))
    (hp : ∀ t, z t ≠ p) (b t : ℝ) :
    z t - p = (z b - p) * Complex.exp (∫ τ in b..t, deriv z τ / (z τ - p)) := by
  set F := fun t => ∫ τ in b..t, deriv z τ / (z τ - p) with hFdef
  have hcont : Continuous fun τ => deriv z τ / (z τ - p) :=
    hz'.div (hz.continuous.sub continuous_const) (fun τ => sub_ne_zero.2 (hp τ))
  have hF : ∀ t, HasDerivAt F (deriv z t / (z t - p)) t := fun t =>
    (hcont.integral_hasStrictDerivAt b t).hasDerivAt
  set g := fun t => (z t - p) * Complex.exp (-F t) with hgdef
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => z t - p) (deriv z t) t := ((hz t).hasDerivAt).sub_const p
    have h2 := ((hF t).neg).cexp
    convert h1.mul h2 using 1
    have : z t - p ≠ 0 := sub_ne_zero.2 (hp t)
    field_simp
    ring
  have hconst : g t = g b :=
    is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) t b
  have hgb : g b = z b - p := by simp [g, F]
  rw [hgb] at hconst
  calc z t - p = (z t - p) * Complex.exp (-F t) * Complex.exp (F t) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = (z b - p) * Complex.exp (F t) := by rw [show (z t - p) * Complex.exp (-F t) = g t from rfl,
        hconst]

/-- A continuous angle function of `z t - p`, based at `b`. -/
private noncomputable def angleFn (z : ℝ → ℂ) (p : ℂ) (b t : ℝ) : ℝ :=
  arg (z b - p) + (∫ τ in b..t, deriv z τ / (z τ - p)).im

private theorem continuous_angleFn {p : ℂ} (hz : Differentiable ℝ z) (hz' : Continuous (deriv z))
    (hp : ∀ t, z t ≠ p) (b : ℝ) : Continuous (angleFn z p b) := by
  have hcont : Continuous fun τ => deriv z τ / (z τ - p) :=
    hz'.div (hz.continuous.sub continuous_const) (fun τ => sub_ne_zero.2 (hp τ))
  unfold angleFn
  exact continuous_const.add (Complex.continuous_im.comp
    (continuous_iff_continuousAt.2 fun t =>
      (hcont.integral_hasStrictDerivAt b t).hasDerivAt.continuousAt))

private theorem circleExp_angleFn {p : ℂ} (hz : Differentiable ℝ z) (hz' : Continuous (deriv z))
    (hp : ∀ t, z t ≠ p) (b t : ℝ) : Circle.exp (angleFn z p b t) = toCircle (z t - p) := by
  set F := ∫ τ in b..t, deriv z τ / (z τ - p)
  have e := exp_logInt hz hz' hp b t
  have hb : z b - p ≠ 0 := sub_ne_zero.2 (hp b)
  have hF : Complex.exp F = (Real.exp F.re : ℝ) • (Circle.exp F.im : ℂ) := by
    rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im F).symm
  rw [e, hF, mul_smul_comm, toCircle_smul (Real.exp_pos _), toCircle_mul hb, toCircle_eq_exp_arg hb,
    ← Circle.exp_add]
  rfl

private theorem IsSimpleClosedCurve.exists_closest (h : IsSimpleClosedCurve z L α) (p : ℂ) :
    ∃ t₁, ∀ t, ‖z t₁ - p‖ ≤ ‖z t - p‖ := by
  obtain ⟨t₁, -, ht₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_isMinOn
    (nonempty_Icc.2 h.pos.le) (f := fun t => ‖z t - p‖)
    ((h.diff.continuous.sub continuous_const).norm.continuousOn)
  refine ⟨t₁, fun t => ?_⟩
  obtain ⟨s, hs, hzs⟩ := h.periodic.exists_mem_Ico₀ h.pos t
  have := ht₁ (Ico_subset_Icc_self hs)
  simp only [mem_ofPred_eq] at this
  rw [hzs]
  exact this

private theorem IsSimpleClosedCurve.re_eq_zero_of_closest (h : IsSimpleClosedCurve z L α) {p : ℂ}
    {t₁ : ℝ}
    (ht₁ : ∀ t, ‖z t₁ - p‖ ≤ ‖z t - p‖) : (deriv z t₁ * conj (z t₁ - p)).re = 0 := by
  have hd : HasDerivAt (fun t => ‖z t - p‖ ^ 2) (2 * inner ℝ (z t₁ - p) (deriv z t₁)) t₁ :=
    (((h.diff t₁).hasDerivAt).sub_const p).norm_sq
  have hmin : IsLocalMin (fun t => ‖z t - p‖ ^ 2) t₁ :=
    Filter.Eventually.of_forall fun t => pow_le_pow_left₀ (norm_nonneg _) (ht₁ t) 2
  have := hmin.hasDerivAt_eq_zero hd
  rw [Complex.inner] at this
  linarith

private theorem IsSimpleClosedCurve.alpha_add_period (h : IsSimpleClosedCurve z L α) (t : ℝ) :
    α (t + L) - α t = α L - α 0 := by
  have e : ∀ s, Circle.exp (α (s + L)) = Circle.exp (α s) := fun s => by
    rw [← h.toCircle_deriv, ← h.toCircle_deriv, h.periodic.deriv s]
  have := Circle.isCoveringMap_exp.eq_of_comp_eq (A := ℝ) (g₁ := fun t => α (t + L) - α t)
    (g₂ := fun _ => α L - α 0) ((h.cont.comp (continuous_id.add continuous_const)).sub h.cont)
    continuous_const ?_ 0 (by simp)
  · exact congr_fun this t
  · ext1 t
    simp only [Function.comp_apply, Circle.exp_sub]
    rw [e t, show L = 0 + L by ring, e 0, div_self', div_self']

private theorem IsSimpleClosedCurve.periodic_integrand (h : IsSimpleClosedCurve z L α) (p : ℂ) :
    Function.Periodic (fun t => deriv z t / (z t - p)) L := fun t => by
  simp only [h.periodic.deriv t, h.periodic t]

/-- **The winding sweep off the curve.** Let $z$ be a simple closed regular curve of period $L$
with a continuous angle $\alpha$ of its velocity, and let $p$ be a point that the curve never meets.
Then the imaginary part of $\int_0^L z'(t) / (z(t) - p) \, dt$, the total change of the angle of
$z(t) - p$ over a period, is $(\alpha(L) - \alpha(0)) / 2 + \sigma$ with $\sigma = \pi$ or
$\sigma = -\pi$. -/
theorem IsSimpleClosedCurve.sweep_eq (h : IsSimpleClosedCurve z L α) {p : ℂ} (hp : ∀ t, z t ≠ p) :
    ∃ σ : ℝ, (σ = π ∨ σ = -π) ∧
      (∫ t in (0 : ℝ)..L, deriv z t / (z t - p)).im = (α L - α 0) / 2 + σ := by
  obtain ⟨t₁, ht₁⟩ := h.exists_closest p
  set q := z t₁ with hq
  have hqp : q - p ≠ 0 := sub_ne_zero.2 (hp t₁)
  have hδ : 0 < ‖q - p‖ := norm_pos_iff.2 hqp
  have horth := h.re_eq_zero_of_closest ht₁
  rw [← hq] at horth
  obtain ⟨φv, hφv_cont, hφv, hφv_diff⟩ := h.exists_secant_lift t₁
  set φu : ℝ → ℝ := fun a => angleFn z p t₁ (t₁ + L * a) with hφu
  have hφu_cont : Continuous φu :=
    (continuous_angleFn h.diff h.cont_deriv hp t₁).comp (by fun_prop)
  set d : ℝ → ℝ := fun a => φu a - φv a with hd
  have hd_cont : Continuous d := hφu_cont.sub hφv_cont
  have hd_exp : ∀ a ∈ Icc (0 : ℝ) 1, Circle.exp (d a) =
      toCircle (z (t₁ + L * a) - p) / toCircle (secantVec z L t₁ a 0) := by
    intro a ha
    simp only [d, φu, Circle.exp_sub, hφv a ha, circleExp_angleFn h.diff h.cont_deriv hp]
  have hv0 : toCircle (secantVec z L t₁ 0 0) = toCircle (deriv z t₁) := by
    rw [secantVec_of_eq_zero (by simp)]; simp
  have hv1 : toCircle (secantVec z L t₁ 1 0) = -toCircle (deriv z t₁) := by
    rw [secantVec_one_zero, h.periodic.deriv t₁, toCircle_neg (h.deriv_ne_zero _)]
  have hu1 : z (t₁ + L * 1) = q := by rw [mul_one, h.periodic t₁]
  have hu0 : z (t₁ + L * 0) = q := by rw [mul_zero, add_zero]
  have horth' : ((toCircle (deriv z t₁) : ℂ) * conj (q - p)).re = 0 := by
    have hn : (0 : ℝ) < ‖deriv z t₁‖ := norm_pos_iff.2 (h.deriv_ne_zero t₁)
    have e : deriv z t₁ = ((‖deriv z t₁‖ : ℝ) : ℂ) * (toCircle (deriv z t₁) : ℂ) := by
      have hn' : ((‖deriv z t₁‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [coe_toCircle (h.deriv_ne_zero t₁)]; field_simp
    rw [e, mul_assoc, Complex.re_ofReal_mul] at horth
    exact (mul_eq_zero.1 horth).resolve_left hn.ne'
  have hne : ∀ a ∈ Icc (0 : ℝ) 1, Circle.exp (d a) ≠ -1 := by
    intro a ha he
    rw [hd_exp a ha, div_eq_iff_eq_mul, neg_one_mul] at he
    rcases ha.1.eq_or_lt with rfl | ha0
    · -- a = 0: the tangent at the closest point is orthogonal to `q - p`
      rw [hu0, hv0] at he
      have hc := congrArg (fun u : Circle => (u : ℂ)) he
      simp only [Circle.coe_neg, coe_toCircle hqp] at hc
      have hn : ((‖q - p‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      have hz1 : (toCircle (deriv z t₁) : ℂ) = -((q - p) / ((‖q - p‖ : ℝ) : ℂ)) := by
        rw [hc, neg_neg]
      have : (toCircle (deriv z t₁) : ℂ) * conj (q - p) = -((‖q - p‖ : ℝ) : ℂ) := by
        rw [hz1, neg_mul, div_mul_eq_mul_div, Complex.mul_conj', pow_two, mul_div_assoc,
          div_self hn, mul_one]
      rw [this, Complex.neg_re, Complex.ofReal_re] at horth'
      linarith
    rcases ha.2.eq_or_lt with rfl | ha1
    · -- a = 1
      rw [hu1, hv1, neg_neg] at he
      have hc := congrArg (fun u : Circle => (u : ℂ)) he
      simp only [coe_toCircle hqp] at hc
      have hn : ((‖q - p‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      have : (toCircle (deriv z t₁) : ℂ) * conj (q - p) = ((‖q - p‖ : ℝ) : ℂ) := by
        rw [← hc, div_mul_eq_mul_div, Complex.mul_conj', pow_two, mul_div_assoc, div_self hn,
          mul_one]
      rw [this, Complex.ofReal_re] at horth'
      linarith
    · -- 0 < a < 1: the point `y` would lie strictly between `p` and `q`
      have hθ0 : 0 < a * (1 - 0) := by linarith
      have hθ1 : a * (1 - 0) < 1 := by linarith
      obtain ⟨κ, hκ, eκ⟩ :=
        secantVec_eq_smul h.diff h.cont_deriv h.periodic h.pos (b := t₁) hθ0 hθ1
      set y := z (t₁ + L * a) with hy
      rw [eκ, show t₁ + L * a * 0 = t₁ by ring, ← hq] at he
      have hyq : y - q ≠ 0 := by
        refine sub_ne_zero.2 (ne_of_lt_period h.pos h.periodic h.inj ?_ ?_)
        · have := mul_pos h.pos ha0; linarith
        · have := mul_lt_mul_of_pos_left ha1 h.pos; linarith
      have hyp : y - p ≠ 0 := sub_ne_zero.2 (hp _)
      rw [toCircle_smul hκ] at he
      have hc := congrArg (fun u : Circle => (u : ℂ)) he
      simp only [Circle.coe_neg, coe_toCircle hyq, coe_toCircle hyp] at hc
      set A := ‖y - p‖ with hA
      set B := ‖y - q‖ with hB
      have hApos : 0 < A := norm_pos_iff.2 hyp
      have hBpos : 0 < B := norm_pos_iff.2 hyq
      have hAc : ((A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
      have hBc : ((B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hBpos.ne'
      have key : (y - p) * ((A + B : ℝ) : ℂ) = (q - p) * (A : ℂ) := by
        field_simp at hc
        push_cast
        linear_combination hc
      have hnorm := congrArg norm key
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
        (by positivity), Real.norm_of_nonneg hApos.le, ← hA] at hnorm
      have hAB : A + B = ‖q - p‖ := by
        have := mul_left_cancel₀ hApos.ne' (hnorm.trans (mul_comm _ _))
        linarith
      have hmin := ht₁ (t₁ + L * a)
      rw [← hy, ← hA] at hmin
      linarith
  have hlt := abs_sub_lt_two_pi zero_le_one hd_cont.continuousOn hne
  have hexp : Circle.exp (d 1 - d 0) = -1 := by
    rw [Circle.exp_sub, hd_exp 1 ⟨zero_le_one, le_rfl⟩, hd_exp 0 ⟨le_rfl, zero_le_one⟩, hu1, hu0,
      hv1, hv0, div_neg, neg_div, div_self']
  obtain hσ := eq_pi_or_of_circleExp_eq_neg_one hexp hlt
  refine ⟨d 1 - d 0, hσ, ?_⟩
  have hsweep : (∫ t in (0 : ℝ)..L, deriv z t / (z t - p)).im = φu 1 - φu 0 := by
    simp only [φu, angleFn, mul_one, mul_zero, add_zero, intervalIntegral.integral_same,
      Complex.zero_im, add_sub_cancel_left]
    rw [(h.periodic_integrand p).intervalIntegral_add_eq t₁ 0, zero_add]
  have hα := h.alpha_add_period t₁
  rw [hsweep]
  simp only [d] at hφv_diff ⊢
  linarith

/-- **No winding far from the curve.** Let $z$ be a simple closed regular curve of period $L$
with a continuous angle $\alpha$ of its velocity, and let $p$ satisfy
$\lvert z(t) \rvert < \lvert p \rvert$ for every $t$. Then the imaginary part of
$\int_0^L z'(t) / (z(t) - p) \, dt$ is $0$. -/
theorem IsSimpleClosedCurve.sweep_eq_zero_of_far (h : IsSimpleClosedCurve z L α) {p : ℂ}
    (hp : ∀ t, ‖z t‖ < ‖p‖) :
    (∫ t in (0 : ℝ)..L, deriv z t / (z t - p)).im = 0 := by
  have hp' : ∀ t, z t ≠ p := fun t he => by
    have := hp t; rw [he] at this; exact lt_irrefl _ this
  set f : ℝ → ℝ := fun t => angleFn z p 0 t - angleFn z p 0 0 with hf
  have hf0 : f 0 = 0 := sub_self _
  have hfc : Continuous f :=
    (continuous_angleFn h.diff h.cont_deriv hp' 0).sub continuous_const
  have hpos : ∀ t, 0 < ((z t - p) * conj (-p)).re := by
    intro t
    have h1 : ((z t - p) * conj (-p)).re = ‖p‖ ^ 2 - (z t * conj p).re := by
      rw [map_neg, mul_neg, sub_mul, Complex.mul_conj']
      simp [← Complex.ofReal_pow]
    have h2 : (z t * conj p).re ≤ ‖z t‖ * ‖p‖ := by
      have := Complex.re_le_norm (z t * conj p)
      rwa [norm_mul, Complex.norm_conj] at this
    have h3 : ‖z t‖ * ‖p‖ < ‖p‖ ^ 2 := by
      have := hp t
      have hp0 : 0 < ‖p‖ := lt_of_le_of_lt (norm_nonneg _) this
      nlinarith
    linarith
  have hne : ∀ t ∈ Icc 0 L, Circle.exp (f t) ≠ -1 := by
    intro t _ he
    rw [hf, Circle.exp_sub, circleExp_angleFn h.diff h.cont_deriv hp',
      circleExp_angleFn h.diff h.cont_deriv hp', div_eq_iff_eq_mul, neg_one_mul] at he
    have hc := congrArg (fun u : Circle => (u : ℂ)) he
    have ht : z t - p ≠ 0 := sub_ne_zero.2 (hp' t)
    have h0 : z 0 - p ≠ 0 := sub_ne_zero.2 (hp' 0)
    simp only [Circle.coe_neg, coe_toCircle ht, coe_toCircle h0] at hc
    have hn0 : (0 : ℝ) < ‖z 0 - p‖ := norm_pos_iff.2 h0
    have hnt : (0 : ℝ) < ‖z t - p‖ := norm_pos_iff.2 ht
    have key : z t - p = (-(‖z t - p‖ / ‖z 0 - p‖) : ℝ) • (z 0 - p) := by
      have hn0' : ((‖z 0 - p‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      have hnt' : ((‖z t - p‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnt.ne'
      rw [Complex.real_smul]
      push_cast
      field_simp at hc ⊢
      linear_combination hc
    have := hpos t
    rw [key, smul_mul_assoc, Complex.smul_re] at this
    have h0' := hpos 0
    rw [smul_eq_mul] at this
    have : 0 < ‖z t - p‖ / ‖z 0 - p‖ := div_pos hnt hn0
    nlinarith
  have hlt := abs_lt_pi_of_zero h.pos.le hfc.continuousOn hne hf0
  have hone : Circle.exp (f L) = 1 := by
    rw [hf, Circle.exp_sub, circleExp_angleFn h.diff h.cont_deriv hp',
      circleExp_angleFn h.diff h.cont_deriv hp', show L = 0 + L by ring, h.periodic 0, div_self']
  have := eq_zero_of_circleExp_eq_one hone (by rw [abs_lt] at hlt ⊢; constructor <;> linarith)
  simpa [hf, angleFn] using this

end Proof

/-- **Rotation index of a simple closed curve.** If $z \colon \mathbb{R} \to \mathbb{C}$ is a simple
closed regular curve of period $L$ with a continuous angle $\alpha$ of its velocity, then either
$\alpha(t + L) - \alpha(t) = 2\pi$ for every $t$, or $\alpha(t + L) - \alpha(t) = -2\pi$ for every
$t$. -/
theorem angle_add_period_sub {z : ℝ → ℂ} {L : ℝ} {α : ℝ → ℝ} (hC : IsSimpleClosedCurve z L α) :
    (∀ t, α (t + L) - α t = 2 * π) ∨ (∀ t, α (t + L) - α t = -(2 * π)) := by
  -- a radius containing the curve
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hC.diff.continuous.continuousOn
  have hbound : ∀ t, ‖z t‖ ≤ M := by
    intro t
    obtain ⟨s, hs, hzs⟩ := hC.periodic.exists_mem_Ico₀ hC.pos t
    rw [hzs]
    exact hM s (Ico_subset_Icc_self hs)
  set R := |M| + 1 with hR
  have hzR : ∀ t, ‖z t‖ < R := fun t => by
    have := hbound t; have := le_abs_self M; linarith
  have hR0 : 0 < R := by positivity
  have hfar : ∀ t, ‖z t‖ < ‖(R : ℂ)‖ := fun t => by
    rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]; exact hzR t
  have hzero := hC.sweep_eq_zero_of_far hfar
  have hp₀ : ∀ t, z t ≠ (R : ℂ) := fun t h => by
    have := hfar t; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨σ₀, hσ₀, hsw₀⟩ := hC.sweep_eq hp₀
  rw [hzero] at hsw₀
  rcases hσ₀ with rfl | rfl
  · right; intro t; rw [hC.alpha_add_period t]; linarith
  · left; intro t; rw [hC.alpha_add_period t]; linarith

end MathlibExt.Geometry.RotationIndex
