/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Monomials
public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.LocalTables
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Basis.SMul
public import MathlibExt.Combinatorics.Enumerative.WardGeneralizedBinomial
import Mathlib.Tactic

/-!
# Rationalization and the ordinary and divided-power ends of the classification
-/

public noncomputable section
open Polynomial Module Finset MetaMathlibExt
open scoped TensorProduct
namespace PolynomialLattice

private def rationalBasis (r : ℕ → ℚ) (hr : ∀ i, r i ≠ 0) : Basis ℕ ℚ ℚ[X] :=
  (basisMonomials ℚ).unitsSMul fun n => Units.mk0 (r n) (hr n)

lemma rationalization (r : ℕ → ℚ) (hr : ∀ i, r i ≠ 0) :
    ∃ e : (ℚ ⊗[ℤ] lattice r) ≃ₗ[ℚ] ℚ[X], ∀ n, e (1 ⊗ₜ[ℤ] generator r n) = monomial n (r n) := by
  obtain ⟨b,hb⟩ := baseChange_basis ℚ r hr
  refine ⟨b.equiv (rationalBasis r hr) (Equiv.refl _), fun n => ?_⟩
  rw [← hb, Basis.equiv_apply, rationalBasis, Basis.unitsSMul_apply]
  simp [Units.smul_def, smul_monomial]

lemma no_levels (n : ℕ) : denominator (fun _ _ => false) n = 1 := by
  simp [denominator, bit, mass]

lemma all_levels (n : ℕ) : denominator (fun _ _ => true) n = n.factorial := by
  apply Nat.factorization_inj (denom_pos ..).ne' n.factorial_ne_zero; ext p; by_cases hp : p.Prime
  · rw [valuation _ hp]; simpa [mass] using mass_compl hp (fun _ => true) n
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Polynomial and divided-power bases are the two extreme prime-power choices.**
Selecting no levels gives the ordinary basis $x^n$. Selecting every level at every prime gives
$x^n/n!$. The assertions are equalities of the individual marked monomials in $\mathbb Q[x]$.

Source: Derived here for the classification posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. The divided-power basis is background from Example 3C.5,
printed pp. 286–287. -/
lemma extremes (n : ℕ) :
    (generator (reciprocal (denominator (fun _ _ => false))) n).val = X ^ n ∧
    (generator (reciprocal (denominator (fun _ _ => true))) n).val =
      monomial n (n.factorial : ℚ)⁻¹ := by
  change monomial n (reciprocal _ n) = X ^ n ∧ monomial n (reciprocal _ n) = _
  simp [reciprocal, no_levels, all_levels, X_pow_eq_monomial]

-- Ward's units-place carry at the base p^k is precisely the carry across the kth p-level.
lemma ward_read (p : Nat.Primes) (s : ℕ → Bool) (i j : ℕ) :
    (chosen p s i j).card = ∑ k ∈ Ico 1 (i + j + 1), if s (k - 1) then
      wardUnitsCarry (p.val ^ k) i j else 0 := by
  unfold chosen carries; rw [filter_filter, ← Nat.cast_id (Finset.card _), ← sum_boole (R := ℕ)]
  apply sum_congr rfl; intro k hk
  have h : 1 < p.val ^ k := one_lt_pow₀ p.property.one_lt (by have := (mem_Ico.mp hk).1; omega)
  by_cases e : s (k - 1) = true <;> simp [wardUnitsCarry, h, e]

end PolynomialLattice
