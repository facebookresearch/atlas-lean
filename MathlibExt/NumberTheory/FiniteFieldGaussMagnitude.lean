/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.GaussSum
import Mathlib.Tactic.Linarith

/-!
# Magnitudes of complex Gauss sums over finite fields

## References

* K. Conrad, *L-functions for Gauss and Jacobi sums*, §1.
-/

namespace FiniteField
variable {F : Type*} [Field F] [Fintype F]

open scoped Classical in
/-- **Magnitude of a finite-field Gauss sum.** Over a field $F$ with $q$ elements, let $\chi$ and
$\psi$ be complex multiplicative and additive characters. If $\psi$ is trivial, the magnitude
is $q-1$ for trivial $\chi$ and zero otherwise. If $\psi$ is nontrivial, it is one for trivial
$\chi$ and $\sqrt q$ otherwise. Multiplicative characters are extended by zero at zero, and the
Gauss sum is $G(\chi,\psi)=\sum_{x\in F}\chi(x)\psi(x)$.

Source: K. Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf), §1, property (1), p. 1. -/
public theorem norm_gaussSum_cases (χ : MulChar F ℂ) (ψ : AddChar F ℂ) :
    ‖gaussSum χ ψ‖ = if ψ = 1 then (if χ = 1 then (Fintype.card F : ℝ) - 1 else 0)
      else if χ = 1 then 1 else Real.sqrt (Fintype.card F) := by
  classical
  by_cases hψ : ψ = 1
  · subst ψ
    by_cases hχ : χ = 1
    · subst χ
      rw [gaussSum_one_one, Complex.norm_natCast, Nat.card_eq_fintype_card, Fintype.card_units]
      simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_pos.ne')]
    · simp [hχ, gaussSum_one_right hχ]
  · by_cases hχ : χ = 1
    · subst χ; simp [hψ, gaussSum_one_left hψ]
    · simp only [hψ, hχ, ite_false]
      have H := gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)
      rw [← star_gaussSum_eq, ← starRingEnd_apply, Complex.mul_conj] at H
      have hr : Complex.normSq (gaussSum χ ψ) = Fintype.card F := by exact_mod_cast H
      rw [← hr, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **When a finite-field Gauss sum vanishes.** Let $F$ be a finite field, and let $\chi$ and
$\psi$ be complex multiplicative and additive characters of $F$, with $\chi$ extended by zero at
zero (the trivial multiplicative character included). The Gauss sum
$G(\chi,\psi)=\sum_{x\in F}\chi(x)\psi(x)$ is zero precisely when $\psi$ is trivial and $\chi$ is
nontrivial.

Source: K. Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf), §1, property (1), p. 1. -/
public theorem gaussSum_eq_zero_iff (χ : MulChar F ℂ) (ψ : AddChar F ℂ) :
    gaussSum χ ψ = 0 ↔ ψ = 1 ∧ χ ≠ 1 := by
  classical
  rw [← norm_eq_zero, norm_gaussSum_cases]
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hsub := (sub_pos.mpr hq).ne'
  have hsqrt := (Real.sqrt_pos.mpr (lt_trans zero_lt_one hq)).ne'
  by_cases hψ : ψ = 1 <;> by_cases hχ : χ = 1 <;> simp [hψ, hχ, hsub, hsqrt]

end FiniteField
