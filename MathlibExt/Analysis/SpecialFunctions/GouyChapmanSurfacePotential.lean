/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gouy–Chapman surface-potential identities

For any real surface potential, if $g$ is its hyperbolic-tangent parameter, the ratio
$(1-g)/(1+g)$ is the exponential of minus half the potential. For any positive real $g$,
the same ratio is the negative hyperbolic tangent of half the logarithm of $g$.

## References

* Andrei Tokmakoff, *Concepts in Biophysical Chemistry*, Chemistry LibreTexts (2021), §6.7,
  “Ion Distributions Near a Charged Interface,” subsection “Gouy–Chapman Model,” the
  unnumbered display following “by setting $x$ to zero.” See
  <https://chem.libretexts.org/@go/page/294298>. The logarithmic expression requires $g > 0$.
-/

namespace MathlibExt.Analysis.SpecialFunctions.GouyChapmanSurfacePotential

private theorem tanh_eq_exp_two_mul (t : ℝ) :
    Real.tanh t = (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
  rw [Real.tanh_eq, two_mul, Real.exp_add, Real.exp_neg]
  field_simp (disch := positivity)

/-- **Surface-potential identities** (Tokmakoff, Section 6.7, corrected reading): for every real
`Φ₀` and `g = tanh(Φ₀/4)`, `exp(-Φ₀/2) = (1 - g)/(1 + g)`; and for every `g > 0`,
`(1 - g)/(1 + g) = -tanh(ln g / 2)`. (The printed chain equals `exp(-Φ₀/2)`, not `g`.)

Source: Tokmakoff, Section 6.7. -/
public theorem surface_potential_identities :
    (∀ Φ₀ : ℝ, Real.exp (-Φ₀ / 2) = (1 - Real.tanh (Φ₀ / 4)) / (1 + Real.tanh (Φ₀ / 4))) ∧
      ∀ g : ℝ, 0 < g → (1 - g) / (1 + g) = -Real.tanh (Real.log g / 2) := by
  constructor
  · intro Φ₀
    have hden : 0 < 1 + Real.tanh (Φ₀ / 4) := by
      simpa only [sub_neg_eq_add, add_comm (Real.tanh (Φ₀ / 4)) 1] using
        sub_pos.mpr (Real.neg_one_lt_tanh (Φ₀ / 4))
    apply (eq_div_iff hden.ne').2
    rw [show -Φ₀ / 2 = -(Φ₀ / 2) by ring, Real.exp_neg, tanh_eq_exp_two_mul,
      show 2 * (Φ₀ / 4) = Φ₀ / 2 by ring]
    field_simp (disch := positivity)
    ring
  · intro g hg
    rw [tanh_eq_exp_two_mul, show 2 * (Real.log g / 2) = Real.log g by ring, Real.exp_log hg]
    ring

end MathlibExt.Analysis.SpecialFunctions.GouyChapmanSurfacePotential
