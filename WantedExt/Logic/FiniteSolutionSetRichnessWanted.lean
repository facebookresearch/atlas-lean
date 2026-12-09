/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public section

namespace MathlibExt.Logic.FiniteSolutionSetRichnessWanted

open scoped BigOperators Matrix

/-- Each exponent vector of total degree at most `d` occurs exactly once. -/
noncomputable def degreeMonomials (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := Fin n) d).toFinset

/-- The vector of all monomials of total degree at most `d`, evaluated at `a`. -/
noncomputable def monomialVector (n d : ℕ) (a : Fin n → ℝ) :
    degreeMonomials n d → ℝ :=
  fun m => MvPolynomial.eval a (MvPolynomial.monomial m.val 1)

/-- For nonempty `S`, this is the average over `a ∈ S` of the outer product of the
degree-at-most-`d` monomial vector at `a` with itself. For empty `S`, it is the zero matrix. -/
noncomputable def uniformMomentMatrix (n d : ℕ) (S : Finset (Fin n → ℝ)) :
    Matrix (degreeMonomials n d) (degreeMonomials n d) ℝ :=
  fun i j => (S.card : ℝ)⁻¹ *
    ∑ a ∈ S, monomialVector n d a i * monomialVector n d a j

/-- Specify when a fixed finite nonempty common-zero set of the equation list `P` is
`(δ, k, ε)`-rich up to degree `d` for the polynomial lists `(P, Q)`: every nonzero
moment-matrix eigenvalue is at least `δ`; each kernel vector has a polynomial
identity derived from `P` with every nonzero multiplier product of degree at most
`k`; and every polynomial in `Q` exceeds `ε` at every point of `S`. Here `d` and `k` are natural
numbers and `δ` and `ε` are strictly positive real numbers.

The monomial index includes the constant monomial, and the distribution is uniform
on `S`; `S` need not contain every common zero. The data requested is the richness
predicate with this characterization, rather than richness of every input set.

Source: Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*,
ICALP 2017, article 80, Definition 3, p. 80:4, and §2.2, Definition 5, p. 80:5.
https://doi.org/10.4230/LIPIcs.ICALP.2017.80 -/
def_wanted richUpToDegree (n : ℕ)
    (P Q : List (MvPolynomial (Fin n) ℝ)) (S : Finset (Fin n → ℝ))
    (hS : S.Nonempty) (hzeros : ∀ a ∈ S, ∀ p ∈ P, MvPolynomial.eval a p = 0)
    (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    {rich : Prop // rich ↔
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (uniformMomentMatrix n d S)) μ →
        μ ≠ 0 → δ ≤ μ) ∧
      (∀ c : degreeMonomials n d → ℝ, uniformMomentMatrix n d S *ᵥ c = 0 →
        ∃ multipliers : Fin P.length → MvPolynomial (Fin n) ℝ,
          (∑ m : degreeMonomials n d, MvPolynomial.monomial m.val (c m)) =
            ∑ i : Fin P.length, multipliers i * P[i] ∧
          ∀ i : Fin P.length, multipliers i * P[i] ≠ 0 →
            (multipliers i * P[i]).totalDegree ≤ k) ∧
      (∀ a ∈ S, ∀ q ∈ Q, ε < MvPolynomial.eval a q)}

end MathlibExt.Logic.FiniteSolutionSetRichnessWanted
