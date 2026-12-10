/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.Action.Basic

@[expose] public section

namespace MathlibExt.Algebra.RingsOfMPolynomialsWanted

universe u v w

/-- The ordinary polynomial ring over `A` in the shifts of `n` unknowns admits an action by
ring endomorphisms extending the given action on coefficients and shifting variables by left
multiplication in `M`. With original generators `MvPolynomial.X (1, i)`, it is the free
`M`-algebra over `A`: every equivariant coefficient homomorphism and choice of generator values
extend uniquely to an equivariant ring homomorphism. The action is expressed explicitly as a
monoid homomorphism into ring endomorphisms, whose multiplication is composition. For the
additive natural-number monoid, represented by `Multiplicative ℕ`, these are difference
polynomials; their equations `f = 0` are difference equations.

Source: Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in
sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33,
https://doi.org/10.1017/fms.2020.14, arXiv:1909.03239v2, Definitions 2.3 and 2.10. -/
public theorem_wanted ringsOfMPolynomials_free
    (M : Type u) [Monoid M] (A : Type v) [CommRing A] [MulSemiringAction M A] (n : ℕ) :
    ∃ σ : M →* (MvPolynomial (M × Fin n) A →+* MvPolynomial (M × Fin n) A),
      (∀ (m : M) (a : A),
        σ m (MvPolynomial.C a) = MvPolynomial.C (m • a)) ∧
      (∀ (m₁ m₂ : M) (i : Fin n),
        σ m₁ (MvPolynomial.X (m₂, i)) = MvPolynomial.X (m₁ * m₂, i)) ∧
      ∀ (B : Type w) [CommRing B] [MulSemiringAction M B] (f : A →+* B),
        (∀ (m : M) (a : A), f (m • a) = m • f a) →
        ∀ x : Fin n → B, ∃! F : MvPolynomial (M × Fin n) A →+* B,
          (∀ a : A, F (MvPolynomial.C a) = f a) ∧
          (∀ i : Fin n, F (MvPolynomial.X (1, i)) = x i) ∧
          (∀ (m : M) (p : MvPolynomial (M × Fin n) A), F (σ m p) = m • F p)

end MathlibExt.Algebra.RingsOfMPolynomialsWanted
