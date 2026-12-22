/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.PoinsotEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two critical sections of the momentum sphere

## i. Overview

A unit complex number supplies the two coefficients in an orthogonal basis of the
section plane. Both basis vectors have length `r`, so the resulting map preserves
the circle equation up to scaling. The first two coordinates recover its input.

## ii. Key results

`separatrix_geometry` identifies each critical section with the circle and computes
the corresponding angular-velocity ellipse by inverting the diagonal inertia map.

## iii. References

The parametrizations are derived here from `Mechanics.Poinsot.separatrixCurve` and
`Mechanics.Poinsot.critical_momentumPolhode`.
-/

@[expose] public section

open Set
open scoped Matrix

namespace Mechanics.Poinsot

private noncomputable def chart (p q r : ℝ) (z : Circle) : Fin 3 → ℝ :=
  ![p * (z : ℂ).re, r * (z : ℂ).im, q * (z : ℂ).re]

private lemma circleSection {p q r d k : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hk : k ≠ 0) (hplane : d * p = k * q) (hsq : p ^ 2 + q ^ 2 = r ^ 2) :
    let S := {L : Fin 3 → ℝ | L ⬝ᵥ L = r ^ 2 ∧ d * L 0 = k * L 2}
    range (fun θ : ℝ => ![p * Real.cos θ, r * Real.sin θ, q * Real.cos θ]) = S ∧
    Nonempty (Circle ≃ₜ S) := by
  intro S
  have mem (z : Circle) : chart p q r z ∈ S := by
    have unit := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at unit
    change chart p q r z ⬝ᵥ chart p q r z = r ^ 2 ∧ d * (p * (z : ℂ).re) = k * (q * (z : ℂ).re)
    constructor
    · rw [Matrix.vec3_dotProduct]
      change p * (z : ℂ).re * (p * (z : ℂ).re) + r * (z : ℂ).im * (r * (z : ℂ).im) +
        q * (z : ℂ).re * (q * (z : ℂ).re) = r ^ 2
      linarith only [congrArg (fun v => v * (z : ℂ).re ^ 2) hsq,
        congrArg (fun v => r ^ 2 * v) unit]
    · rw [← mul_assoc, hplane, mul_assoc]
  have onto (L : Fin 3 → ℝ) (hL : L ∈ S) : ∃ z, chart p q r z = L := by
    obtain ⟨norm, plane⟩ := hL
    let x := L 0 / p
    let y := L 1 / r
    have hx : p * x = L 0 := mul_div_cancel₀ _ hp.ne'
    have hy : r * y = L 1 := mul_div_cancel₀ _ hr.ne'
    have hz : q * x = L 2 := by
      apply mul_left_cancel₀ hk
      rw [← mul_assoc, ← hplane, mul_assoc, hx, plane]
    have unit : x ^ 2 + y ^ 2 = 1 := by
      rw [Matrix.vec3_dotProduct, ← hx, ← hy, ← hz] at norm
      apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
      linarith only [norm, congrArg (fun v => v * x ^ 2) hsq]
    let w : ℂ := ⟨x, y⟩
    have hw : ‖w‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      change x * x + y * y = (1 : ℝ) ^ 2
      linarith only [unit]
    let z : Circle := ⟨w, by
      change w ∈ Metric.sphere (0 : ℂ) 1
      simpa only [Metric.mem_sphere, dist_zero_right] using hw⟩
    refine ⟨z, ?_⟩
    funext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have inj : Function.Injective (chart p q r) := by
    intro z w h
    exact Circle.ext (Complex.ext (mul_left_cancel₀ hp.ne' (congrFun h 0))
      (mul_left_cancel₀ hr.ne' (congrFun h 1)))
  have cont : Continuous (chart p q r) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : Circle => p * (z : ℂ).re)
      fun_prop
    · change Continuous (fun z : Circle => r * (z : ℂ).im)
      fun_prop
    · change Continuous (fun z : Circle => q * (z : ℂ).re)
      fun_prop
  have e (θ : ℝ) : chart p q r (Circle.exp θ) =
      ![p * Real.cos θ, r * Real.sin θ, q * Real.cos θ] := by
    simp only [chart, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  constructor
  · ext L
    constructor
    · rintro ⟨θ, rfl⟩
      have on := mem (Circle.exp θ)
      rw [e] at on
      exact on
    · intro hL
      obtain ⟨z, hz⟩ := onto L hL
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨θ, (e θ).symm.trans hz⟩
  · let f : Circle → S := fun z => ⟨chart p q r z, mem z⟩
    have bij : Function.Bijective f := by
      refine ⟨fun _ _ he => inj (congrArg Subtype.val he), ?_⟩
      rintro ⟨L, hL⟩
      obtain ⟨z, hz⟩ := onto L hL
      exact ⟨z, Subtype.ext hz⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij)
      (cont.subtype_mk mem)⟩

private lemma scales {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (s : Fin 2) :
    let p := r * Real.sqrt (b / (a + b))
    let q := sign s * r * Real.sqrt (a / (a + b))
    Real.sqrt a * p = sign s * Real.sqrt b * q ∧ p ^ 2 + q ^ 2 = r ^ 2 := by
  intro p q
  have hs : sign s ^ 2 = 1 := by fin_cases s <;> norm_num [sign]
  constructor
  · unfold p q
    rw [Real.sqrt_div hb.le, Real.sqrt_div ha.le]
    calc
      _ = sign s ^ 2 * (Real.sqrt a * (r * (Real.sqrt b / Real.sqrt (a + b)))) := by
        rw [hs, one_mul]
      _ = _ := by ring
  · unfold p q
    rw [mul_pow, mul_pow, mul_pow, hs, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
    ring

/-- For strictly ordered principal moments `0 < a < b < c` and `r > 0`, each signed
section of the critical momentum level is the range of `separatrixCurve` and is
homeomorphic to `Circle`. Its angular-velocity preimage on the critical polhode is
the range of the same curve divided componentwise by the principal moments. -/
theorem separatrix_geometry {a b c r : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : 0 < r) (s : Fin 2) :
    let J := ![a, b, c]
    range (separatrixCurve J r s) = separatrix J r s ∧
    Nonempty (Circle ≃ₜ separatrix J r s) ∧
    poinsotPolhode J r (r ^ 2 / (2 * b)) ∩ (momentum J ⁻¹' separatrix J r s) =
      range (fun θ : ℝ => fun i => separatrixCurve J r s θ i / J i) := by
  intro J
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have pos (i : Fin 3) : 0 < J i := by fin_cases i <;> simp [J, ha, hb, hc]
  have h₁ := sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)
  have h₂ := sub_pos.mpr (one_div_lt_one_div_of_lt hb hbc)
  have hn : sign s ≠ 0 := by fin_cases s <;> norm_num [sign]
  obtain ⟨plane, norm⟩ := scales (r := r) h₁ h₂ s
  have hs : range (separatrixCurve J r s) = separatrix J r s ∧
      Nonempty (Circle ≃ₜ separatrix J r s) :=
    circleSection (mul_pos hr (Real.sqrt_pos.mpr (div_pos h₂ (add_pos h₁ h₂)))) hr
      (mul_ne_zero hn (Real.sqrt_pos.mpr h₂).ne') plane norm
  have sub : separatrix J r s ⊆ momentumPolhode J r (r ^ 2 / (2 * b)) := by
    rw [(critical_momentumPolhode ha hab hbc r).1]
    fin_cases s
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨hs.1, hs.2, ?_⟩
  ext ω
  constructor
  · rintro ⟨_, h⟩
    have mem : momentum J ω ∈ separatrix J r s := h
    rw [← hs.1] at mem
    obtain ⟨θ, eq⟩ := mem
    refine ⟨θ, ?_⟩
    funext i
    change separatrixCurve J r s θ i / J i = ω i
    rw [eq, momentum, Matrix.mulVec_diagonal, mul_div_cancel_left₀ _ (pos i).ne']
  · rintro ⟨θ, rfl⟩
    have eq : momentum J (fun i => separatrixCurve J r s θ i / J i) =
        separatrixCurve J r s θ := by
      funext i
      rw [momentum, Matrix.mulVec_diagonal, mul_div_cancel₀ _ (pos i).ne']
    have mem : separatrixCurve J r s θ ∈ separatrix J r s := hs.1 ▸ mem_range_self θ
    have back : momentum J (fun i => separatrixCurve J r s θ i / J i) ∈ separatrix J r s := by
      rw [eq]
      exact mem
    exact ⟨sub back, back⟩

end Mechanics.Poinsot
