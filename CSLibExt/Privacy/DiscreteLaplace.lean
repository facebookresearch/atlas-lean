/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Privacy.DiscreteMechanisms
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The discrete Laplace (two-sided geometric) distribution

`twoSidedGeometric` is the noise law on `ℤ` for `0 ≤ α < 1`.
For `s > 0`, the discrete Laplace law of scale `s` uses `α = exp (-(1 / s))`.
The comparison with the continuous Laplace measure is out of scope: no
relation between its Lebesgue density and this probability mass function is proved here.

For an integer-valued query `f`, the law of `f x + Z` is `PMF.map` by
`z ↦ f x + z`. For discrete Laplace noise of scale `s > 0`,
`twoSidedGeometric_map_eq_geomMech` identifies this law with `geomMech`
at budget `1 / s`. Privacy and tail bounds are not proved here.

## References

* Arpita Ghosh, Tim Roughgarden, and Mukund Sundararajan,
  *Universally Utility-Maximizing Privacy Mechanisms*, SIAM Journal on Computing
  41(6), 2012, pp. 1673–1693, Example 2.1, equation (1) and Figure 1(a).
* Clément L. Canonne, Gautam Kamath, and Thomas Steinke,
  *The Discrete Gaussian for Differential Privacy*, Journal of Privacy and
  Confidentiality 12(1), 2022, Definition 4.1, equation (4.1)
  (Advances in Neural Information Processing Systems 33, 2020, Definition 10).
-/

public section

namespace Cslib.Crypto.Privacy

open CSLibExt.Privacy.DiscreteMechanisms
open scoped ENNReal

/-- **The two-sided geometric distribution.** For decay `α : ℝ≥0∞` with `α < 1`,
this is the probability mass function on `ℤ` obtained by normalizing the weights
`α ^ z.natAbs`. At `α = 0` it is the point mass at `0`, consistent with the
natural-power convention `0 ^ 0 = 1` (Ghosh, Roughgarden, and Sundararajan,
2012, Example 2.1, equation (1) and the zero-decay case stated after it). -/
noncomputable def twoSidedGeometric (α : ℝ≥0∞) (hα : α < 1) : PMF ℤ :=
  if h : 0 < α then
    PMF.normalize (geomUnnorm α) (geomUnnorm_tsum_ne_zero α h hα)
      (geomUnnorm_tsum_ne_top α h hα)
  else PMF.pure 0

/-- **Zero decay.** At `α = 0` the two-sided geometric law is the point mass at `0`. -/
theorem twoSidedGeometric_zero (h : (0 : ℝ≥0∞) < 1) :
    twoSidedGeometric 0 h = PMF.pure 0 := by
  simp [twoSidedGeometric]

/-- **Two-sided geometric mass.** For `0 ≤ α < 1`, the mass at `z` is
`((1 - α) / (1 + α)) * α ^ z.natAbs`, with `0 ^ 0 = 1`
(Ghosh, Roughgarden, and Sundararajan, 2012, Example 2.1, equation (1)). -/
theorem twoSidedGeometric_apply (α : ℝ≥0∞) (hα : α < 1) (z : ℤ) :
    twoSidedGeometric α hα z = (1 - α) / (1 + α) * α ^ z.natAbs := by
  rcases eq_zero_or_pos α with rfl | h
  · rw [twoSidedGeometric_zero, PMF.pure_apply]
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, zero_pow (Int.natAbs_ne_zero.mpr hz)]
  · rw [twoSidedGeometric, dite_eq_left h, PMF.normalize_apply, geomUnnorm_inv_tsum α h hα,
      geomUnnorm_apply, mul_comm]

/-- **Additive release with two-sided geometric noise.** For `ε > 0` and an
integer-valued query `f`, adding noise of decay `exp (-ε)` to `f x` gives
`geomMech f ε hε x`. At `ε = 1 / s` with `s > 0`, this is the additive
release with discrete Laplace noise of scale `s` (Canonne, Kamath, and Steinke,
2022, Definition 4.1 for the scale convention). -/
theorem twoSidedGeometric_map_eq_geomMech {D : Type*} (f : D → ℤ) (ε : ℝ) (hε : 0 < ε)
    (x : D) :
    (twoSidedGeometric (ENNReal.ofReal (Real.exp (-ε)))
      (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)))).map
        (fun z ↦ f x + z) = geomMech f ε hε x := by
  have hα : ENNReal.ofReal (Real.exp (-ε)) = ENNReal.ofReal (geomAlpha ε) := by
    rw [← inv_inv (ENNReal.ofReal (geomAlpha ε)), ← geomExp_eq_inv,
      Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos ε)]
  classical
  ext o
  rw [PMF.map_apply, tsum_eq_single (o - f x)]
  · rw [ite_eq_left (by omega), twoSidedGeometric_apply, hα, geomMech_apply,
      geomUnnorm_inv_tsum _ (geomRho_pos ε) (geomRho_lt_one ε hε), geomUnnorm_apply, mul_comm]
  · intro z hz
    exact ite_eq_right (by omega)


universe u

/-- **The discrete Laplace (two-sided geometric) distribution.** For `0 ≤ α < 1`, a
probability mass function on all integers is `twoSidedGeometric α hα` exactly when its mass
at every `z` is `((1 - α) / (1 + α)) * α ^ z.natAbs`. The parameter type encodes
nonnegativity, and `PMF` includes normalization. The natural exponent includes `α = 0`,
with `0 ^ 0 = 1`, giving the point mass at zero.

For scale `s > 0`, the decay `α = exp (-1 / s)` defines the discrete Laplace law.
For any integer-valued query `f`, the geometric mechanism releases `f x + Z`: its law is
the image of this noise law under `z ↦ f x + z`, agreeing with `geomMech` at budget `1 / s`.
The positive-scale hypothesis is the standard scale condition in the cited definition.

Sources: Arpita Ghosh, Tim Roughgarden, and Mukund Sundararajan,
*Universally Utility-Maximizing Privacy Mechanisms*, SIAM Journal on Computing 41(6),
2012, Example 2.1, equation (1); Clément L. Canonne, Gautam Kamath, and Thomas Steinke,
*The Discrete Gaussian for Differential Privacy*, Advances in Neural Information Processing
Systems 33, 2020, Definition 10. -/
theorem discreteLaplace_characterization (α : ℝ≥0∞) (hα : α < 1) :
    (∀ p : PMF ℤ, p = twoSidedGeometric α hα ↔
      ∀ z : ℤ, p z = (1 - α) / (1 + α) * α ^ z.natAbs) ∧
    (∀ (s : ℝ) (hs : 0 < s), α = ENNReal.ofReal (Real.exp (-1 / s)) →
      ∀ (D : Type u) (f : D → ℤ) (x : D),
        (twoSidedGeometric α hα).map (fun z ↦ f x + z) =
          geomMech f (1 / s) (one_div_pos.mpr hs) x) := by
  refine ⟨fun p ↦ ⟨fun h z ↦ by rw [h, twoSidedGeometric_apply],
    fun h ↦ PMF.ext fun z ↦ by rw [h z, twoSidedGeometric_apply]⟩, ?_⟩
  intro s hs hαs D f x
  have h := twoSidedGeometric_map_eq_geomMech f (1 / s) (one_div_pos.mpr hs) x
  simp only [← neg_div, ← hαs] at h
  exact h

end Cslib.Crypto.Privacy
