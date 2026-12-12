/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# Burkholder's function under conformal subordination: the second-order inequality

Write Burkholder's function in the radial variables `a = |x|`, `b = |y|` as
`Φ(a, b) = (b - (p-1) a)(a + b)^{p-1}` (up to the positive factor `α_p`). For `x, y` in a Euclidean
space, the Hessian of `U(x, y) = Φ(|x|, |y|)` at a point with `x ≠ 0 ≠ y`, applied to an increment
`(H, K)`, is

`Φ_aa h₁² + (Φ_a / a) |h₂|² + 2 Φ_ab h₁ k₁ + Φ_bb k₁² + (Φ_b / b) |k₂|²`,

where `h₁ = ⟪H, x/|x|⟫`, `k₁ = ⟪K, y/|y|⟫` and `h₂`, `k₂` are the orthogonal parts. If `K` is
*conformal* in the plane (`E k₁² = E k₂² = s`, `E k₁ k₂ = 0`, i.e. `E K² = 0` for complex `K`), the
expected form is `conformalForm p a b X Y m s` with `X = E h₁²`, `Y = E |h₂|²`, `m = E h₁ k₁`.

Bañuelos–Janakiraman (Trans. AMS 360 (2008), Thm 1.3) show that for `p ≥ 2` this form is
nonpositive as soon as `p s ≤ (p - 1)(X + Y)`, i.e. `(p/(p-1)) d⟨Y¹⟩ ≤ d⟨X⟩`. That is the
infinitesimal content of `‖Y‖_p ≤ (p - 1)‖X‖_p`, which after rescaling gives
`‖Y‖_p ≤ √(p(p-1)/2) ‖X‖_p` for conformal `Y` with `d⟨Y⟩ ≤ d⟨X⟩`.

## Main results

* `conformalForm_eq`: an exact identity writing the form as `(a + b)^{p-3}` times
  `p t (p s - (p-1)(X + Y)) - p(p-1)(p-2) a (X + 2m + s) - p(p-2) a t s / b` with `t = a + b`.
  (Our own derivation; the paper's argument is not reproduced.)
* `conformalForm_nonpos`: the BJ inequality, for `p ≥ 2`, `a ≥ 0`, `b > 0`, `m² ≤ X s`.
* `hasDerivAt_bjΦ_a`, …, `hasDerivAt_bjΦb_b`: the closed forms used in `conformalForm` are the
  partial derivatives of `bjΦ`, so the inequality is about `Φ` itself.
-/

/-- Burkholder's function in radial variables, without the factor `α_p`. -/
noncomputable def bjΦ (p a b : ℝ) : ℝ := (b - (p - 1) * a) * (a + b) ^ (p - 1)

/-- `Φ_a / a`, in a form that stays valid at `a = 0`. -/
noncomputable def bjΦa1 (p a b : ℝ) : ℝ := -(p * (p - 1)) * (a + b) ^ (p - 2)

/-- `Φ_b`. -/
noncomputable def bjΦb (p a b : ℝ) : ℝ :=
  (a + b) ^ (p - 2) * ((a + b) + (p - 1) * (b - (p - 1) * a))

/-- `Φ_aa`. -/
noncomputable def bjΦaa (p a b : ℝ) : ℝ :=
  (p - 1) * (a + b) ^ (p - 3) * (-2 * (p - 1) * (a + b) + (p - 2) * (b - (p - 1) * a))

/-- `Φ_ab`. -/
noncomputable def bjΦab (p a b : ℝ) : ℝ := -(p * (p - 1) * (p - 2)) * a * (a + b) ^ (p - 3)

/-- `Φ_bb`. -/
noncomputable def bjΦbb (p a b : ℝ) : ℝ :=
  (p - 1) * (a + b) ^ (p - 3) * (2 * (a + b) + (p - 2) * (b - (p - 1) * a))

/-- The expected second-order form of `U(x, y) = Φ(|x|, |y|)` along an increment whose
`y`-part is conformal: `X = E h₁²`, `Y = E |h₂|²`, `m = E h₁ k₁`, `s = E k₁² = E k₂²`. -/
noncomputable def conformalForm (p a b X Y m s : ℝ) : ℝ :=
  bjΦaa p a b * X + bjΦa1 p a b * Y + 2 * bjΦab p a b * m + (bjΦbb p a b + bjΦb p a b / b) * s

lemma rpow_sub_two_eq {t : ℝ} (ht : 0 < t) (p : ℝ) : t ^ (p - 2) = t ^ (p - 3) * t := by
  rw [show p - 2 = (p - 3) + 1 by ring, Real.rpow_add_one ht.ne']

lemma rpow_sub_one_eq {t : ℝ} (ht : 0 < t) (p : ℝ) : t ^ (p - 1) = t ^ (p - 3) * t * t := by
  rw [show p - 1 = ((p - 3) + 1) + 1 by ring, Real.rpow_add_one ht.ne',
    Real.rpow_add_one ht.ne']

/-- The exact identity behind the Bañuelos–Janakiraman inequality. -/
theorem conformalForm_eq {p a b : ℝ} (hb : 0 < b) (ht : 0 < a + b) (X Y m s : ℝ) :
    conformalForm p a b X Y m s = (a + b) ^ (p - 3) *
      (p * (a + b) * (p * s - (p - 1) * (X + Y)) - p * (p - 1) * (p - 2) * a * (X + 2 * m + s)
        - p * (p - 2) * a * (a + b) * s / b) := by
  unfold conformalForm bjΦaa bjΦa1 bjΦab bjΦbb bjΦb
  rw [rpow_sub_two_eq ht]
  field_simp
  ring

/-- **Bañuelos–Janakiraman, second-order form.** For `p ≥ 2`, the expected Hessian form of
Burkholder's function along an increment `(H, K)` with `K` conformal and
`p E k₁² ≤ (p - 1) E |H|²` is nonpositive. The only coupling hypothesis is Cauchy–Schwarz,
`m² ≤ X s`. -/
theorem conformalForm_nonpos {p a b X Y m s : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 < b)
    (hX : 0 ≤ X) (hs : 0 ≤ s) (hm : m ^ 2 ≤ X * s) (hsub : p * s ≤ (p - 1) * (X + Y)) :
    conformalForm p a b X Y m s ≤ 0 := by
  have ht : 0 < a + b := by linarith
  rw [conformalForm_eq hb ht]
  apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.le _)
  have hp0 : 0 ≤ p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hXms : 0 ≤ X + 2 * m + s := by nlinarith [sq_nonneg (X - s), sq_nonneg (m + X)]
  have h1 : p * (a + b) * (p * s - (p - 1) * (X + Y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h2 : 0 ≤ p * (p - 1) * (p - 2) * a * (X + 2 * m + s) := by
    have : 0 ≤ p - 1 := by linarith
    positivity
  have h3 : 0 ≤ p * (p - 2) * a * (a + b) * s / b := by positivity
  linarith

/-- The constant `p/(p-1)` cannot be lowered: at `a = 0`, with `X = (p/(p-1)) s`, `Y = 0`,
`m = 0`, the form vanishes. -/
theorem conformalForm_axis {p b s : ℝ} (hp : 1 < p) (hb : 0 < b) :
    conformalForm p 0 b (p / (p - 1) * s) 0 0 s = 0 := by
  have hb' : 0 < 0 + b := by linarith
  rw [conformalForm_eq hb hb']
  have : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### The closed forms are the partial derivatives of `Φ` -/

theorem hasDerivAt_bjΦ_a {p a b : ℝ} (ht : 0 < a + b) :
    HasDerivAt (fun a => bjΦ p a b) (a * bjΦa1 p a b) a := by
  have h1 : HasDerivAt (fun a : ℝ => b - (p - 1) * a) (-(p - 1)) a := by
    simpa using ((hasDerivAt_id a).const_mul (p - 1)).const_sub b
  have h2 : HasDerivAt (fun a : ℝ => (a + b) ^ (p - 1)) (1 * (p - 1) * (a + b) ^ (p - 1 - 1)) a :=
    ((hasDerivAt_id a).add_const b).rpow_const (Or.inl ht.ne')
  convert h1.mul h2 using 1
  · ext a; rfl
  unfold bjΦa1
  rw [show p - 1 - 1 = p - 2 by ring, rpow_sub_one_eq ht, rpow_sub_two_eq ht]
  ring

theorem hasDerivAt_bjΦ_b {p a b : ℝ} (ht : 0 < a + b) :
    HasDerivAt (fun b => bjΦ p a b) (bjΦb p a b) b := by
  have h1 : HasDerivAt (fun b : ℝ => b - (p - 1) * a) 1 b := (hasDerivAt_id b).sub_const _
  have h2 : HasDerivAt (fun b : ℝ => (a + b) ^ (p - 1)) (1 * (p - 1) * (a + b) ^ (p - 1 - 1)) b :=
    ((hasDerivAt_id b).const_add a).rpow_const (Or.inl ht.ne')
  convert h1.mul h2 using 1
  · ext b; rfl
  unfold bjΦb
  rw [show p - 1 - 1 = p - 2 by ring, rpow_sub_one_eq ht, rpow_sub_two_eq ht]
  ring

theorem hasDerivAt_bjΦa_a {p a b : ℝ} (ht : 0 < a + b) :
    HasDerivAt (fun a => a * bjΦa1 p a b) (bjΦaa p a b) a := by
  have h2 : HasDerivAt (fun a : ℝ => (a + b) ^ (p - 2)) (1 * (p - 2) * (a + b) ^ (p - 2 - 1)) a :=
    ((hasDerivAt_id a).add_const b).rpow_const (Or.inl ht.ne')
  have := (hasDerivAt_id a).mul (h2.const_mul (-(p * (p - 1))))
  convert this using 1
  · ext a; simp [bjΦa1]
  · unfold bjΦaa
    rw [show p - 2 - 1 = p - 3 by ring, rpow_sub_two_eq ht]
    simp only [id]
    ring

theorem hasDerivAt_bjΦa_b {p a b : ℝ} (ht : 0 < a + b) :
    HasDerivAt (fun b => a * bjΦa1 p a b) (bjΦab p a b) b := by
  have h2 : HasDerivAt (fun b : ℝ => (a + b) ^ (p - 2)) (1 * (p - 2) * (a + b) ^ (p - 2 - 1)) b :=
    ((hasDerivAt_id b).const_add a).rpow_const (Or.inl ht.ne')
  have := (h2.const_mul (-(p * (p - 1)))).const_mul a
  convert this using 1
  · ext b; simp [bjΦa1]
  · unfold bjΦab
    rw [show p - 2 - 1 = p - 3 by ring]
    ring

theorem hasDerivAt_bjΦb_b {p a b : ℝ} (ht : 0 < a + b) :
    HasDerivAt (fun b => bjΦb p a b) (bjΦbb p a b) b := by
  have h1 : HasDerivAt (fun b : ℝ => (a + b) + (p - 1) * (b - (p - 1) * a)) (1 + (p - 1) * 1) b :=
    ((hasDerivAt_id b).const_add a).add (((hasDerivAt_id b).sub_const _).const_mul (p - 1))
  have h2 : HasDerivAt (fun b : ℝ => (a + b) ^ (p - 2)) (1 * (p - 2) * (a + b) ^ (p - 2 - 1)) b :=
    ((hasDerivAt_id b).const_add a).rpow_const (Or.inl ht.ne')
  convert h2.mul h1 using 1
  · ext b; rfl
  unfold bjΦbb
  rw [show p - 2 - 1 = p - 3 by ring, rpow_sub_two_eq ht]
  ring

end MathlibExt.Probability.Martingale.BurkholderConformal
