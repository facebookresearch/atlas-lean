/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition

/-!
# Tests for the decomposition of rational primes in a quadratic field
-/

set_option autoImplicit false

@[expose] public section

namespace QuadraticFieldPrimeDecompositionTest

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- In a quadratic field, a prime with Kronecker symbol `-1` is not split. -/
example (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (h : MetaMathlibExt.kroneckerSym (discr K) p = -1) : quadraticSplittingSign K p ≠ 1 := by
  rw [quadraticSplittingSign_eq_kroneckerSym_discr hK hp, h]
  decide

/-- An inert prime has norm `p²`. -/
example (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (h : MetaMathlibExt.kroneckerSym (discr K) p = -1) :
    Ideal.absNorm (Ideal.span {(p : integralClosure ℤ K)}) = p ^ 2 :=
  (primeDecomposition_inert_of_kroneckerSym_discr hK hp h).2

/-- In `𝓞 K`, a prime with Kronecker symbol `1` is the product of two distinct conjugate prime
ideals of norm `p`. -/
example (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (h : MetaMathlibExt.kroneckerSym (discr K) p = 1) :
    ∃ P Q : Ideal (𝓞 K), P ≠ Q ∧ Ideal.span {(p : 𝓞 K)} = P * Q ∧
      Ideal.absNorm P = p ∧ Ideal.absNorm Q = p := by
  obtain ⟨P, Q, hPQ, -, -, hspan, hP, hQ, -⟩ := (primeDecomposition_kroneckerSym_discr hK hp).2.1 h
  exact ⟨P, Q, hPQ, hspan, hP, hQ⟩

#check @primeDecomposition_kroneckerSym_discr
#check @quadraticSplittingSign_eq_kroneckerSym_discr
#check @primeDecomposition_ramified_of_kroneckerSym_discr
#check @primeDecomposition_split_of_kroneckerSym_discr
#check @primeDecomposition_inert_of_kroneckerSym_discr

end QuadraticFieldPrimeDecompositionTest
