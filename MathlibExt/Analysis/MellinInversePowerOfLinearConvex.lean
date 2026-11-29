/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInversePowerOfLinear
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The inverse Mellin transform of `(s - a)^{-m}` is nonnegative, decreasing and convex

For an integer `m ≥ 2` and real numbers `a < σ`, let
$$I(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} x^{-s}(s-a)^{-m}\,\frac{ds}{2\pi i}
  \qquad (x > 0),$$
Mathlib's `mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x`. Then `I(x) ≥ 0` for every `x > 0`, and if
moreover `a ≥ 0`, then `I` is decreasing (non-increasing) and convex on `(0, ∞)`. This is
Oesterlé's Lemme 1 of §3.3.

## Proof

By `MetaMathlibExt.mellinInv_inv_sub_pow`, `I(x) = ψ(-log x)` for `x > 0`, where
`ψ(t) = e^{a t} max(t, 0)^{m-1} / (m-1)!`. The function `ψ` is nonnegative. For `a ≥ 0` it is
nondecreasing, and convex as a product of two nonnegative nondecreasing convex functions,
`t ↦ e^{a t}` and `t ↦ max(t, 0)^{m-1}`. Since `-log` is convex and decreasing on `(0, ∞)`,
`ψ ∘ (-log)` is convex and decreasing there.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 1 and its proof (p. 315).
-/

@[expose] public section

namespace MetaMathlibExt

open Complex Set
open scoped ComplexOrder

namespace MellinInversePowerOfLinearConvex

/-- The profile `ψ(t) = e^{a t} max(t, 0)^n / n!`, so that the inverse Mellin transform of
`(s - a)^{-(n+1)}` at `x > 0` is `ψ(-log x)`. -/
noncomputable def profile (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (a * t) * max t 0 ^ n / n.factorial

/-- The profile `ψ(t) = e^{a t} max(t, 0)^n / n!` is nonnegative. -/
theorem profile_nonneg (a : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ profile a n t := by
  unfold profile
  have : 0 ≤ max t 0 := le_max_right t 0
  positivity

/-- For `a ≥ 0` the profile `ψ(t) = e^{a t} max(t, 0)^n / n!` is nondecreasing. -/
theorem monotone_profile {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : Monotone (profile a n) := by
  intro s t hst
  unfold profile
  have h0 : 0 ≤ max s 0 := le_max_right s 0
  have h1 : max s 0 ≤ max t 0 := max_le_max hst le_rfl
  have h2 : Real.exp (a * s) ≤ Real.exp (a * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst ha)
  gcongr

/-- For `a ≥ 0` the profile `ψ(t) = e^{a t} max(t, 0)^n / n!` is convex on `ℝ`: it is `1/n!` times
the product of the nonnegative nondecreasing convex functions `e^{a t}` and `max(t, 0)^n`. -/
theorem convexOn_profile {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : ConvexOn ℝ univ (profile a n) := by
  have hexp : ConvexOn ℝ univ (fun t : ℝ => Real.exp (a * t)) := by
    simpa [Function.comp_def] using convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ a)
  have hmax : ConvexOn ℝ univ (fun t : ℝ => max t 0) :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hpow : ConvexOn ℝ univ (fun t : ℝ => max t 0 ^ n) :=
    hmax.pow (fun t _ => le_max_right t 0) n
  have hmono_exp : Monotone (fun t : ℝ => Real.exp (a * t)) :=
    fun s t hst => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst ha)
  have hmono_pow : Monotone (fun t : ℝ => max t 0 ^ n) :=
    fun s t hst => pow_le_pow_left₀ (le_max_right s 0) (max_le_max hst le_rfl) n
  have hmul := hexp.mul hpow (fun t _ => (Real.exp_pos _).le)
    (fun t _ => pow_nonneg (le_max_right t 0) n) ((hmono_exp.monovary hmono_pow).monovaryOn univ)
  refine (hmul.smul (inv_nonneg.2 (Nat.cast_nonneg n.factorial))).congr fun t _ => ?_
  simp [profile, smul_eq_mul, div_eq_inv_mul, mul_comm]

/-- For `m ≥ 2`, `a < σ` and `x > 0`, the inverse Mellin transform of `(s - a)^{-m}` at `x` is
`ψ(-log x)`, with `ψ = profile a (m - 1)`. -/
theorem mellinInv_eq_profile {m : ℕ} (hm : 2 ≤ m) {a σ x : ℝ} (ha : a < σ) (hx : 0 < x) :
    mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x = (profile a (m - 1) (-Real.log x) : ℂ) := by
  rcases le_total x 1 with hx1 | hx1
  · rw [mellinInv_inv_sub_pow_of_le_one hm ha hx hx1]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    rw [profile, max_eq_left (by linarith), abs_of_nonpos hlog, Real.rpow_def_of_pos hx,
      show Real.log x * -a = a * -Real.log x by ring]
  · rw [mellinInv_inv_sub_pow_of_one_le hm ha hx1]
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [profile, max_eq_right (by linarith), zero_pow (by omega)]
    simp

end MellinInversePowerOfLinearConvex

open MellinInversePowerOfLinearConvex

/-- **The inverse Mellin transform of `(s - a)^{-m}` is nonnegative, decreasing and convex.** Let
`m ≥ 2` be an integer and let `a < σ` be real numbers, and let
$$I(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} x^{-s}(s-a)^{-m}\,\frac{ds}{2\pi i}
  \qquad (x > 0).$$
Then `I(x) ≥ 0` for every `x > 0`. If moreover `a ≥ 0`, then `I` is decreasing (non-increasing)
and convex on `(0, ∞)`.

Here `I(x)` is Mathlib's `mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x`, a complex number, and
`0 ≤ I(x)` is the order of `ComplexOrder`: `I(x)` is real and nonnegative. Monotonicity and
convexity are stated for the real part, which is `I(x)` by the first conjunct.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 1 and its proof (p. 315), where
"positive" means nonnegative. -/
theorem mellinInv_inv_sub_pow_nonneg_antitoneOn_convexOn {m : ℕ} (hm : 2 ≤ m) {a σ : ℝ}
    (ha : a < σ) :
    (∀ x : ℝ, 0 < x → 0 ≤ mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x) ∧
      (0 ≤ a →
        AntitoneOn (fun x : ℝ => (mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x).re) (Ioi 0) ∧
          ConvexOn ℝ (Ioi 0) (fun x : ℝ => (mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x).re)) := by
  have hre : EqOn (fun x : ℝ => profile a (m - 1) (-Real.log x))
      (fun x : ℝ => (mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x).re) (Ioi 0) := fun x hx => by
    simp only [mellinInv_eq_profile hm ha (mem_Ioi.1 hx), ofReal_re]
  refine ⟨fun x hx => ?_, fun ha0 => ⟨fun x hx y hy hxy => ?_, ?_⟩⟩
  · rw [mellinInv_eq_profile hm ha hx]
    exact zero_le_real.2 (profile_nonneg a (m - 1) _)
  · rw [← hre hx, ← hre hy]
    exact monotone_profile ha0 (m - 1)
      (neg_le_neg (Real.log_le_log (mem_Ioi.1 hx) hxy))
  · have himage : (fun x : ℝ => -Real.log x) '' Ioi 0 = univ := by
      refine eq_univ_of_forall fun t => ⟨Real.exp (-t), Real.exp_pos _, ?_⟩
      simp
    have hlog : ConvexOn ℝ (Ioi 0) (fun x : ℝ => -Real.log x) :=
      strictConcaveOn_log_Ioi.concaveOn.neg
    have hcomp := (himage ▸ convexOn_profile ha0 (m - 1)).comp hlog
      (himage ▸ (monotone_profile ha0 (m - 1)).monotoneOn univ)
    exact hcomp.congr hre

end MetaMathlibExt
