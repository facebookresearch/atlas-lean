/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# The sign of `f x - f x₀` near a point where the derivative does not vanish

If `f : ℝ → ℝ` has a derivative `f' > 0` at `x₀`, then `f x₀ < f x` for every `x > x₀` close
enough to `x₀`, and `f x < f x₀` for every `x < x₀` close enough to `x₀`; when `f' < 0` the
inequalities are reversed. Mathlib's `eventually_nhdsWithin_sign_eq_of_deriv_pos` states the same
for a root `x₀` of `f`, in terms of `deriv f x₀`.

Remark, not proved here: these conclusions do not make `f` monotone on a neighbourhood of `x₀`.
For example, `x + 2 x² sin (1/x)`, extended by `0` at `0`, has derivative `1` at `0` and is monotone
on no neighbourhood of `0`.

## Main results

* `eventually_lt_of_hasDerivAt_pos`: for `HasDerivAt f f' x₀` with `f' > 0`, eventually
  `f x₀ < f x` to the right of `x₀` and `f x < f x₀` to the left of `x₀`.
* `eventually_lt_of_hasDerivAt_neg`: for `HasDerivAt f f' x₀` with `f' < 0`, eventually
  `f x < f x₀` to the right of `x₀` and `f x₀ < f x` to the left of `x₀`.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Analysis.Calculus

/-- **Positive derivative at a point: $f$ is below $f(x_0)$ just left and above it just right.**
If $f : \mathbb{R} \to \mathbb{R}$ has derivative $f' > 0$ at $x_0$, then $f(x_0) < f(x)$ for
every $x > x_0$ close enough to $x_0$, and $f(x) < f(x_0)$ for every $x < x_0$ close enough to
$x_0$.

Source: derived here from `hasDerivAt_iff_tendsto_slope` and `slope_pos_iff`. -/
theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' x₀ : ℝ} (hf : HasDerivAt f f' x₀)
    (hpos : 0 < f') : (∀ᶠ x in 𝓝[>] x₀, f x₀ < f x) ∧ ∀ᶠ x in 𝓝[<] x₀, f x < f x₀ := by
  have hs : ∀ᶠ x in 𝓝[≠] x₀, 0 < slope f x₀ x :=
    (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hpos)
  constructor
  · filter_upwards [nhdsGT_le_nhdsNE x₀ hs, self_mem_nhdsWithin] with x hx hx0
    exact (slope_pos_iff hx0).1 hx
  · filter_upwards [nhdsLT_le_nhdsNE x₀ hs, self_mem_nhdsWithin] with x hx hx0
    exact (slope_pos_iff_gt hx0).1 hx

/-- **Negative derivative at a point: $f$ is above $f(x_0)$ just left and below it just right.**
If $f : \mathbb{R} \to \mathbb{R}$ has derivative $f' < 0$ at $x_0$, then $f(x) < f(x_0)$ for
every $x > x_0$ close enough to $x_0$, and $f(x_0) < f(x)$ for every $x < x_0$ close enough to
$x_0$.

Source: derived here from `eventually_lt_of_hasDerivAt_pos` applied to $-f$. -/
theorem eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x₀ : ℝ} (hf : HasDerivAt f f' x₀)
    (hneg : f' < 0) : (∀ᶠ x in 𝓝[>] x₀, f x < f x₀) ∧ ∀ᶠ x in 𝓝[<] x₀, f x₀ < f x := by
  obtain ⟨h1, h2⟩ := eventually_lt_of_hasDerivAt_pos hf.neg (neg_pos.2 hneg)
  exact ⟨h1.mono fun x hx => neg_lt_neg_iff.1 hx, h2.mono fun x hx => neg_lt_neg_iff.1 hx⟩

end MathlibExt.Analysis.Calculus
