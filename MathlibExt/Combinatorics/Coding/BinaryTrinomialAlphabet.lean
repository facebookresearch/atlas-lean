/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import MathlibExt.NumberTheory.GaussPrimitiveRoots
import Mathlib.Tactic

/-!
# Explicit binary extension fields from trinomials

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §§D.6.3–D.6.4, Proposition D.6.1, pp. 535–536.
-/

namespace MathlibExt.Combinatorics.Coding

open Polynomial

private lemma two_primitive_three_pow (ℓ : ℕ) :
    IsPrimitiveRoot (2 : ZMod (3 ^ (ℓ + 1))) (Nat.totient (3 ^ (ℓ + 1))) := by
  have base : IsPrimitiveRoot (2 : ZMod 3) (Nat.totient 3) := by
    rw [show (2 : ZMod 3) = -1 by decide, Nat.totient_prime Nat.prime_three]
    exact IsPrimitiveRoot.neg_one 3 (by decide)
  cases ℓ with
  | zero => simpa using base
  | succ k =>
    exact MathlibExt.NumberTheory.GaussPrimitiveRoots.isPrimitiveRoot_prime_pow
      3 Nat.prime_three (by decide) 2 base (by decide) _ (by omega)

private lemma binary_cyclotomic (ℓ : ℕ) :
    cyclotomic (3 ^ (ℓ + 1)) (ZMod 2) = X ^ (2 * 3 ^ ℓ) + X ^ (3 ^ ℓ) + 1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_three, Nat.mul_comm 2, pow_mul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ac_rfl

/-- **Irreducible binary trinomials.** For every natural $ℓ$, the polynomial
$X^{2\cdot3^ℓ}+X^{3^ℓ}+1$ is irreducible over $\mathbb F_2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.6.4, Proposition D.6.1, p. 536 (attributed there to
Lidl and Niederreiter). -/
public theorem irreducible_binary_trinomial (ℓ : ℕ) :
    Irreducible (X ^ (2 * 3 ^ ℓ) + X ^ (3 ^ ℓ) + 1 : (ZMod 2)[X]) := by
  rw [← binary_cyclotomic]
  have hcop := (show Nat.Coprime 2 3 by decide).pow_right (ℓ + 1)
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree
    (Nat.prime_two.coprime_iff_not_dvd.mp hcop) dvd_rfl
  rw [natDegree_cyclotomic, ← orderOf_units, ZMod.coe_unitOfCoprime]
  exact (two_primitive_three_pow ℓ).eq_orderOf

/-- **The quotient field alphabet.** For $ℓ∈\mathbb N$, the quotient of $\mathbb F_2[X]$
by $X^{2\cdot3^ℓ}+X^{3^ℓ}+1$ is a field of characteristic two, and its cardinality is
$2^{2\cdot3^ℓ}$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.6.3, p. 535 (quotient representation), and §D.6.4,
Proposition D.6.1, p. 536 (choice of polynomial). -/
public theorem binary_trinomial_field_card (ℓ : ℕ) :
    let f := (X ^ (2 * 3 ^ ℓ) + X ^ (3 ^ ℓ) + 1 : (ZMod 2)[X])
    IsField (AdjoinRoot f) ∧ CharP (AdjoinRoot f) 2 ∧
      Nat.card (AdjoinRoot f) = 2 ^ (2 * 3 ^ ℓ) := by
  intro f
  have hf : Irreducible f := irreducible_binary_trinomial ℓ
  let : Fact (Irreducible f) := ⟨hf⟩
  let b := AdjoinRoot.powerBasis hf.ne_zero
  let := Module.Finite.of_basis b.basis
  refine ⟨AdjoinRoot.isField_iff_irreducible.mpr hf,
    (Algebra.charP_iff (ZMod 2) _ 2).mp inferInstance, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, b.finrank]
  change 2 ^ (AdjoinRoot.powerBasis hf.ne_zero).dim = _
  rw [AdjoinRoot.powerBasis_dim, show f = _ from (binary_cyclotomic ℓ).symm, natDegree_cyclotomic,
    Nat.totient_prime_pow_succ Nat.prime_three]
  simp [Nat.mul_comm]

end MathlibExt.Combinatorics.Coding
