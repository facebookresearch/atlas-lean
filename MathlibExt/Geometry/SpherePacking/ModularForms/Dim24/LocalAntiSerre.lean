/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/ModularForms/Derivative/AntiSerreDerPos.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A local anti-Serre derivative lemma

Lee's anti-Serre derivative lemma [Lee, Prop. 3.5] says that if a quasimodular form `F` has
Serre derivative `∂ₖ F ≥ 0` on `(0, t₀)` along the imaginary axis and `F(it₀) > 0`, then
`F(it) > 0` for all `0 < t ≤ t₀`; with positivity of `F` near `i∞` this gives positivity on the
whole axis [Lee, Cor. 3.6]. For the "harder" inequality of the 24-dimensional sphere packing
proof Lee applies the same argument to a function of `t` that is not the restriction of a
holomorphic function, on a bounded interval [Lee, Remark 3.7 and proof of Prop. 6.8].

Here is that real-variable version. Let `d > 0` satisfy `d' = -2π e d` (for `d(t) = Δ(it)` and
`e(t) = E₂(it)`), and define the Serre derivative of weight `k` of `f` by
`∂ₖ f = -(2π)⁻¹ f' - (k/12) e f`. Then `(f d^{-k/12})' = -2π d^{-k/12} ∂ₖ f`, so if `∂ₖ f > 0` on
`(a, b)` and `f(b) > 0`, then `f > 0` on `(a, b]`.

## Main statements

* `pos_of_serre_pos_Ioc`: the local anti-Serre derivative lemma.

## References

* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Sections 3 and 6.3.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open Real Set

/-- The derivative of `f · d^{-a}` when `d' = -2π e d`, written through the Serre-type
combination `-(2π)⁻¹ f' - a e f`. -/
private lemma hasDerivAt_mul_rpow_neg {f d : ℝ → ℝ} {f' e a x : ℝ} (hf : HasDerivAt f f' x)
    (hd : HasDerivAt d (-2 * π * (e * d x)) x) (hdx : 0 < d x) :
    HasDerivAt (fun y => f y * d y ^ (-a))
      (-2 * π * d x ^ (-a) * (-(2 * π)⁻¹ * f' - a * e * f x)) x := by
  have hpow : HasDerivAt (fun y => d y ^ (-a)) (-2 * π * (e * d x) * (-a) * d x ^ (-a - 1)) x :=
    hd.rpow_const (Or.inl hdx.ne')
  refine (hf.mul hpow).congr_deriv ?_
  have h1 : d x ^ (-a - 1) * d x = d x ^ (-a) := by
    rw [Real.rpow_sub_one hdx.ne', div_mul_cancel₀ _ hdx.ne']
  have hπ : (2 * π) ≠ 0 := by positivity
  rw [← h1]
  field_simp
  ring

/-- [Lee, Prop. 3.5 and Remark 3.7, in the form used in the proof of Prop. 6.8] A local
anti-Serre derivative lemma. Let $a, b, k \in \mathbb{R}$ and
$f, f', d, e : \mathbb{R} \to \mathbb{R}$. Suppose that for every $x \in (a, b]$ we have
$d(x) > 0$, $d$ has derivative
$-2\pi\,e(x)\,d(x)$ at $x$, and $f$ has derivative $f'(x)$ at $x$. If
$-\frac{1}{2\pi} f'(x) - \frac{k}{12}\,e(x)\,f(x) > 0$ for every $x \in (a, b)$ and $f(b) > 0$, then
$f(x) > 0$ for every $x \in (a, b]$. -/
public theorem _root_.MathlibExt.SerreDerivative.pos_of_serre_pos_Ioc {f f' d e : ℝ → ℝ} {a b k : ℝ}
    (hd : ∀ x ∈ Ioc a b, 0 < d x)
    (hdd : ∀ x ∈ Ioc a b, HasDerivAt d (-2 * π * (e x * d x)) x)
    (hfd : ∀ x ∈ Ioc a b, HasDerivAt f (f' x) x)
    (hserre : ∀ x ∈ Ioo a b, 0 < -(2 * π)⁻¹ * f' x - k / 12 * e x * f x)
    (hb : 0 < f b) : ∀ x ∈ Ioc a b, 0 < f x := by
  set Q : ℝ → ℝ := fun y => f y * d y ^ (-(k / 12))
  have hQd : ∀ x ∈ Ioc a b, HasDerivAt Q (-2 * π * d x ^ (-(k / 12)) *
      (-(2 * π)⁻¹ * f' x - k / 12 * e x * f x)) x := fun x hx =>
    hasDerivAt_mul_rpow_neg (hfd x hx) (hdd x hx) (hd x hx)
  have hanti : StrictAntiOn Q (Ioc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc a b)
      (fun x hx => (hQd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_)
    rw [interior_Ioc] at hx
    rw [(hQd x (Ioo_subset_Ioc_self hx)).deriv]
    have hdx := hd x (Ioo_subset_Ioc_self hx)
    have := mul_pos (Real.rpow_pos_of_pos hdx (-(k / 12))) (hserre x hx)
    nlinarith [Real.pi_pos]
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hxb | hxb
  · rw [hxb]
    exact hb
  · have hbmem : b ∈ Ioc a b := ⟨hx.1.trans hxb, le_rfl⟩
    have hQb : 0 < Q b := mul_pos hb (Real.rpow_pos_of_pos (hd b hbmem) _)
    have hQx : Q b < Q x := hanti hx hbmem hxb
    exact pos_of_mul_pos_left (hQb.trans hQx) (Real.rpow_pos_of_pos (hd x hx) _).le

end MathlibExt.Geometry.SpherePacking.Dim24
