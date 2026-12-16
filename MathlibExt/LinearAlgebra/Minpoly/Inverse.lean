/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Minimal polynomial of an inverse operator

Reversing the coefficients changes an annihilating relation for an invertible operator into one
for its inverse. Applying this in both directions shows that the minimal degree stays the same.

## Main results

* `Module.End.minpoly_inv_unit`: reverse the minimal polynomial and divide by its constant
  coefficient to get the monic minimal polynomial of the inverse.
-/

public section

open Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem aeval_reverse_inv_eq_zero (u : (End K V)ˣ) (p : K[X])
    (hp : aeval (u : End K V) p = 0) : aeval (↑u⁻¹ : End K V) p.reverse = 0 := by
  let n := p.natDegree
  have h (q : K[X]) (hq : q.natDegree ≤ n) :
      aeval (↑u⁻¹ : End K V) (reflect n q) * (u : End K V) ^ n = aeval (u : End K V) q := by
    refine induction_with_natDegree_le (fun f : K[X] ↦
      aeval (↑u⁻¹ : End K V) (reflect n f) * (u : End K V) ^ n = aeval (u : End K V) f)
      n (by simp) ?_ ?_ q hq
    · intro i a _ hi
      have hpow : (↑u⁻¹ : End K V) ^ (n - i) * (u : End K V) ^ n = (u : End K V) ^ i := by
        suffices h' : (u⁻¹) ^ (n - i) * u ^ n = u ^ i by simpa using congrArg Units.val h'
        calc
          _ = (u⁻¹) ^ (n - i) * (u ^ (n - i) * u ^ i) := by rw [← pow_add, Nat.sub_add_cancel hi]
          _ = _ := by simp [← mul_assoc]
      simp only [reflect_C_mul_X_pow, revAt_le hi, map_mul, map_pow, aeval_C, aeval_X,
        mul_assoc, hpow]
    · intro f g _ _ hf hg
      rw [reflect_add, map_add, add_mul, hf, hg, map_add]
  exact ((u.isUnit.pow n).mul_left_eq_zero).mp ((h p le_rfl).trans hp)

/-- **Minimal polynomial of an inverse operator.** Let $T$ be an invertible endomorphism of a
finite-dimensional vector space over a field. If $p$ is its minimal polynomial, the minimal
polynomial of $T^{-1}$ is the reversal of $p$ divided by $p(0)$; this constant coefficient is
nonzero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 14, p. 152](https://linear.axler.net/LADR4e.pdf#page=166), which asks for the
inverse's minimal polynomial in a specified real or complex quintic case. The general formula
for arbitrary invertible operators in finite dimension over any field is derived here. -/
theorem minpoly_inv_unit [FiniteDimensional K V] (u : (End K V)ˣ) :
    minpoly K (↑u⁻¹ : End K V) =
      (minpoly K (u : End K V)).reverse * C ((minpoly K (u : End K V)).coeff 0)⁻¹ := by
  let p := minpoly K (u : End K V)
  have hp : p ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral _)
  have h₀ : p.coeff 0 ≠ 0 :=
    LinearMap.minpoly_coeff_zero_of_injective ((isUnit_iff _).mp u.isUnit).1
  have hdvd (t : (End K V)ˣ) : minpoly K (↑t⁻¹ : End K V) ∣ (minpoly K (t : End K V)).reverse :=
    minpoly.dvd _ _ (aeval_reverse_inv_eq_zero t _ (minpoly.aeval K _))
  have hdeg (t : (End K V)ˣ) :
      (minpoly K (↑t⁻¹ : End K V)).natDegree ≤ (minpoly K (t : End K V)).natDegree :=
    (natDegree_le_of_dvd (hdvd t) (reverse_eq_zero.not.mpr
      (minpoly.ne_zero (LinearMap.isIntegral _)))).trans (reverse_natDegree_le _)
  change minpoly K (↑u⁻¹ : End K V) = p.reverse * C (p.coeff 0)⁻¹
  apply Eq.symm
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (LinearMap.isIntegral _)) ?_
    (dvd_mul_of_dvd_left (hdvd u) _) ?_
  · rw [← trailingCoeff_eq_coeff_zero h₀, ← reverse_leadingCoeff]
    exact monic_mul_leadingCoeff_inv (reverse_eq_zero.not.mpr hp)
  · refine ((natDegree_mul_C_le _ _).trans (reverse_natDegree_le p)).trans ?_
    simpa only [inv_inv] using hdeg u⁻¹

end Module.End
