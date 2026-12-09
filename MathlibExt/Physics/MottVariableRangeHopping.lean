/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Mott's three-dimensional variable-range hopping law

`MathlibExt.Physics.mott_variable_range_hopping`, declared here in the `MathlibExt.Physics`
namespace, proves the exact optimum of the idealized three-dimensional hopping factor for
positive localization length, constant density of states,
Boltzmann constant, and temperature. Its positive numerical constants are independent of these
parameters. The conductance scale is an arbitrary real number.

The private lemma `MathlibExt.Physics.mott_cost_bound` bounds the cost using a nonnegative
polynomial factorization. Fourth-power identities give the radius and temperature scaling.

## Main results

- `MathlibExt.Physics.mott_variable_range_hopping` (declared in this module): existence of
  positive numerical constants, a positive characteristic temperature, and a globally
  maximizing positive radius with the stated radius and conductance formulas.

## References

P. A. Lee, *8.512 Theory of Solids II*, MIT OpenCourseWare (Spring 2009), Lecture 8,
"Mott's Variable Range Hopping", pp. 1–2, Eqs. (5)–(9),
https://ocw.mit.edu/courses/8-512-theory-of-solids-ii-spring-2009/9466f80d96d2a7c69af5e72b69d78539_MIT8_512s09_lec08.pdf.
For experimental background, see Skorupskii et al. (2022), https://doi.org/10.1111/nyas.14906,
and Xie et al. (2020), §3.2.1.1, https://doi.org/10.1021/acs.chemrev.9b00766.
-/

public section

namespace MathlibExt.Physics

private lemma mott_cost_bound (a b r R : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hR : 0 < R) (hb : b = a * r ^ 4 / 3) :
    4 * a * r / 3 ≤ a * R + b / R ^ 3 := by
  have hfactor : 0 ≤ a * (R - r) ^ 2 * (3 * R ^ 2 + 2 * R * r + r ^ 2) := by
    positivity
  have hdiff : a * R + b / R ^ 3 - 4 * a * r / 3 =
      a * (R - r) ^ 2 * (3 * R ^ 2 + 2 * R * r + r ^ 2) / (3 * R ^ 3) := by
    rw [hb]
    field_simp
    ring
  have hnonneg : 0 ≤ a * R + b / R ^ 3 - 4 * a * r / 3 := by
    rw [hdiff]
    exact div_nonneg hfactor (by positivity)
  linarith

set_option linter.unusedVariables.analyzeTactics true in
/-- **Optimal hop radius in Mott's three-dimensional hopping model.**
Mott's three-dimensional variable-range hopping estimate, stated as the exact optimization
of its idealized model.

The model takes a localization length `ξ > 0`, a constant density of states `N > 0` near the
Fermi energy (no Coulomb gap), and a Boltzmann constant `k > 0`. The available energy spacing
within a sphere of radius `R > 0` is `W R = 3 / (4 * π * R ^ 3 * N)` (lecture Eq. (6)), and at
temperature `T > 0` the dimensionless hop factor is
`hop R T = exp (-2 * R / ξ) * exp (-W R / (k * T))` (lecture Eq. (5)).

There exist positive numerical constants `cR` and `cT`, independent of the material parameters
and of temperature, such that a positive characteristic temperature `T₀` satisfies
`k * T₀ = cT / (N * ξ ^ 3)` (lecture Eq. (9), up to the model-dependent numerical factor `cT`).
At every positive temperature the hop factor attains its maximum over `R > 0` at a radius
`Rbar = cR * (ξ / (N * k * T)) ^ (1 / 4)` (lecture Eq. (7)), and scaling that optimal factor by
a conductance scale `Gstar` gives `Gstar * exp (-(T₀ / T) ^ (1 / 4))` (lecture Eq. (8) for the
idealized estimate). Real powers are used. `Gstar` and the modeled conductance are numerical
values in the same fixed conductance unit; the optimization concerns the dimensionless hop
factor, independently of the choice of that unit.

Scope. This declaration asserts only exact consequences of the displayed idealized estimate.
The page's approximate law for a measured conductance in strongly disordered systems at low
temperature is not asserted here: no measured conductance, empirical error tolerance, or
low-temperature cutoff appears, and the statement does not require any measurement to obey the
formula. Approximate constancy of the density of states near the Fermi energy is represented by
the constant parameter `N`. The exact values of the numerical constants are not specified; they
are specific to the estimate rather than universal experimental prefactors.

Sources. P. A. Lee, *8.512 Theory of Solids II*, MIT OpenCourseWare (Spring 2009), Lecture 8,
"Mott's Variable Range Hopping", pp. 1–2, Eqs. (5)–(9),
https://ocw.mit.edu/courses/8-512-theory-of-solids-ii-spring-2009/9466f80d96d2a7c69af5e72b69d78539_MIT8_512s09_lec08.pdf.
For experimental background, see Skorupskii et al. (2022), https://doi.org/10.1111/nyas.14906,
and Xie et al. (2020), §3.2.1.1, https://doi.org/10.1021/acs.chemrev.9b00766. -/
public theorem mott_variable_range_hopping :
    ∃ cR cT : ℝ, 0 < cR ∧ 0 < cT ∧
      ∀ (ξ N k Gstar : ℝ) (hξ : 0 < ξ) (hN : 0 < N) (hk : 0 < k),
        let W : ℝ → ℝ := fun R => 3 / (4 * Real.pi * R ^ 3 * N)
        let hop : ℝ → ℝ → ℝ := fun R T =>
          Real.exp (-2 * R / ξ) * Real.exp (-W R / (k * T))
        ∃ T₀ : ℝ, 0 < T₀ ∧ k * T₀ = cT / (N * ξ ^ 3) ∧
          ∀ (T : ℝ) (hT : 0 < T), ∃ Rbar : ℝ, 0 < Rbar ∧
            IsMaxOn (fun R => hop R T) (Set.Ioi 0) Rbar ∧
            Rbar = cR * (ξ / (N * k * T)) ^ (1 / 4 : ℝ) ∧
            Gstar * hop Rbar T = Gstar * Real.exp (-((T₀ / T) ^ (1 / 4 : ℝ)))
    := by
  let cR : ℝ := (9 / (8 * Real.pi)) ^ (1 / 4 : ℝ)
  let cT : ℝ := (8 * cR / 3) ^ 4
  have hcR : 0 < cR := Real.rpow_pos_of_pos (by positivity) _
  have hcT : 0 < cT := by dsimp [cT]; positivity
  have hcR4 : cR ^ 4 = 9 / (8 * Real.pi) := by
    simpa only [cR, Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (x := 9 / (8 * Real.pi))
        (by positivity) (by norm_num : (4 : ℕ) ≠ 0))
  refine ⟨cR, cT, hcR, hcT, ?_⟩
  intro ξ N k Gstar hξ hN hk W hop
  let T₀ : ℝ := cT / (N * ξ ^ 3 * k)
  have hT₀ : 0 < T₀ :=
    div_pos hcT (mul_pos (mul_pos hN (pow_pos hξ 3)) hk)
  refine ⟨T₀, hT₀, ?_, ?_⟩
  · dsimp [T₀]
    field_simp
  · intro T hT
    let r : ℝ := cR * (ξ / (N * k * T)) ^ (1 / 4 : ℝ)
    have hden : 0 < N * k * T := mul_pos (mul_pos hN hk) hT
    have hr : 0 < r := mul_pos hcR (Real.rpow_pos_of_pos (div_pos hξ hden) _)
    have hr4 : r ^ 4 = (9 / (8 * Real.pi)) * (ξ / (N * k * T)) := by
      dsimp [r]
      rw [mul_pow, hcR4]
      congr 1
      simpa only [Nat.cast_ofNat, one_div] using
        (Real.rpow_inv_natCast_pow (x := ξ / (N * k * T))
          (by positivity) (by norm_num : (4 : ℕ) ≠ 0))
    let a : ℝ := 2 / ξ
    let b : ℝ := 3 / (4 * Real.pi * N * k * T)
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : b = a * r ^ 4 / 3 := by
      rw [hr4]
      dsimp [a, b]
      field_simp
      ring
    have hhop (R : ℝ) : hop R T = Real.exp (-(a * R + b / R ^ 3)) := by
      dsimp [hop, W, a, b]
      rw [← Real.exp_add]
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have hopt : a * r + b / r ^ 3 = 8 * r / (3 * ξ) := by
      rw [hb]
      dsimp [a]
      field_simp
      ring
    have hfour : (8 * r / (3 * ξ)) ^ 4 = T₀ / T := by
      rw [div_pow, mul_pow, hr4]
      dsimp [T₀, cT]
      simp only [div_pow, mul_pow, hcR4]
      field_simp
    have hroot : (T₀ / T) ^ (1 / 4 : ℝ) = 8 * r / (3 * ξ) := by
      rw [← hfour]
      simpa only [Nat.cast_ofNat, one_div] using
        (Real.pow_rpow_inv_natCast (x := 8 * r / (3 * ξ))
          (by positivity) (by norm_num : (4 : ℕ) ≠ 0))
    refine ⟨r, hr, ?_, rfl, ?_⟩
    · rw [isMaxOn_iff]
      intro R hR
      rw [hhop, hhop]
      apply Real.exp_le_exp.mpr
      rw [hopt]
      have hbound := mott_cost_bound a b r R ha hr hR hb
      dsimp [a] at hbound
      have heq : 4 * (2 / ξ) * r / 3 = 8 * r / (3 * ξ) := by ring
      rw [heq] at hbound
      linarith
    · rw [hhop, hopt, hroot]

end MathlibExt.Physics
