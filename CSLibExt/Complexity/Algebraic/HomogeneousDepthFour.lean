/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# Homogeneous depth-four arithmetic circuits

A layered sum-product-sum-product circuit is a sum of products of factors, each factor
presented as a sum of monomials. The two product layers have separate fan-in bounds.
Homogeneity requires homogeneous factors and a common sum of factor degrees across the
summands. This file defines the model, not a reduction to depth four or a lower bound.

Source: Ankit Gupta, Pritish Kamath, Neeraj Kayal and Ramprasad Saptharishi,
*Approaching the Chasm at Depth Four*, ECCC TR12-098.
[Revision 3](https://eccc.weizmann.ac.il/report/2012/098/revision/3/download), p. 2, gives the layered
form and the two product fan-in bounds.
[Revision 2](https://eccc.weizmann.ac.il/report/2012/098/revision/2/download), p. 2 (equation (1) and
footnote 2), gives the homogeneity convention; §7, p. 13, defines formal degree by taking
maxima at sums and adding degrees at products.
-/

open scoped BigOperators

namespace Cslib.Complexity.Algebraic

/-- A depth-four circuit presents each top summand as a product of factors and each
factor as a sum of monomial gates. Each monomial gate stores its exponent vector and
coefficient; repeated gates are counted as separate occurrences. -/
structure DepthFourCircuit (σ : Type*) (R : Type*) where
  summandCount : ℕ
  factorCount : Fin summandCount → ℕ
  monomialCount : (i : Fin summandCount) → Fin (factorCount i) → ℕ
  exponents : (i : Fin summandCount) → (j : Fin (factorCount i)) →
    Fin (monomialCount i j) → σ →₀ ℕ
  coefficient : (i : Fin summandCount) → (j : Fin (factorCount i)) →
    Fin (monomialCount i j) → R

namespace DepthFourCircuit

variable {σ R : Type*} (c : DepthFourCircuit σ R)

/-- Each upper product has at most `a` factors, and each bottom product uses at most
`t` variable occurrences, counted with multiplicity. These are syntactic bounds: a
zero coefficient or cancellation does not remove a gate. -/
def HasProductFanIn (a t : ℕ) : Prop :=
  (∀ i, c.factorCount i ≤ a) ∧ ∀ i j k, (c.exponents i j k).degree ≤ t

/-- The size counts the output sum gate, each upper product gate, each factor sum gate,
and each listed monomial gate, with variables and scalar coefficients free. -/
def size : ℕ :=
  1 + ∑ i : Fin c.summandCount, (1 + ∑ j : Fin (c.factorCount i), (1 + c.monomialCount i j))

/-- The formal degree of the depth-three presentation is the largest number of affine
linear factors in a summand, and is zero for an empty sum. The interpretation as a
sum of products of affine linear forms uses bottom fan-in at most one. -/
def depthThreeFormalDegree : ℕ :=
  Finset.univ.sup c.factorCount

/-- The depth-three formal degree is bounded by `a` exactly when every summand has at
most `a` factors. -/
theorem depthThreeFormalDegree_le_iff (a : ℕ) :
    c.depthThreeFormalDegree ≤ a ↔ ∀ i, c.factorCount i ≤ a := by
  simp [depthThreeFormalDegree, Finset.sup_le_iff]

variable [CommSemiring R]

/-- The polynomial of a factor is the sum of its listed monomials. -/
noncomputable def factorPolynomial (i : Fin c.summandCount) (j : Fin (c.factorCount i)) :
    MvPolynomial σ R :=
  ∑ k : Fin (c.monomialCount i j), MvPolynomial.monomial (c.exponents i j k) (c.coefficient i j k)

/-- The circuit polynomial is the sum of the products of the corresponding factors. -/
noncomputable def polynomial : MvPolynomial σ R :=
  ∑ i : Fin c.summandCount, ∏ j : Fin (c.factorCount i), c.factorPolynomial i j

/-- At an input assignment `x`, evaluate the circuit by summing the products of the
factor values. The value of a listed monomial is its coefficient times the product of
powers of the assigned variable values. -/
noncomputable def evaluate (x : σ → R) : R :=
  ∑ i : Fin c.summandCount, ∏ j : Fin (c.factorCount i),
    ∑ k : Fin (c.monomialCount i j),
      c.coefficient i j k * (c.exponents i j k).prod (fun s e => x s ^ e)

/-- Direct gate evaluation agrees with substitution in the circuit polynomial. -/
theorem eval_polynomial (x : σ → R) :
    MvPolynomial.eval x c.polynomial = c.evaluate x := by
  simp [polynomial, factorPolynomial, evaluate, MvPolynomial.eval_monomial]

/-- A circuit is homogeneous at degree `d` if the factors in every summand are
homogeneous and their degrees sum to `d`. In particular a zero factor is allowed at
any assigned degree, as in `MvPolynomial.IsHomogeneous`. -/
def IsHomogeneousAt (d : ℕ) : Prop :=
  ∀ i, ∃ degree : Fin (c.factorCount i) → ℕ,
    (∑ j, degree j) = d ∧ ∀ j, (c.factorPolynomial i j).IsHomogeneous (degree j)

/-- A homogeneous depth-four circuit represents a homogeneous polynomial of the
chosen common degree. -/
theorem isHomogeneous_polynomial {d : ℕ} (h : c.IsHomogeneousAt d) :
    c.polynomial.IsHomogeneous d := by
  unfold polynomial
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  obtain ⟨degree, hd, hdeg⟩ := h i
  rw [← hd]
  exact MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => hdeg j

end DepthFourCircuit

end Cslib.Complexity.Algebraic

end
