/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace WantedExt.Logic.NullstellensatzWanted

open MvPolynomial Cslib.Logic.LegacyPL
open scoped BigOperators

/-- The Boolean equation for variable `j`. -/
noncomputable def booleanPolynomial (F : Type*) [Field F] {σ : Type*} (j : σ) :
    MvPolynomial σ F := X j ^ 2 - X j

/-- The ideal imposing all Boolean equations. -/
noncomputable def booleanIdeal (F σ : Type*) [Field F] : Ideal (MvPolynomial σ F) :=
  Ideal.span (Set.range (booleanPolynomial F : σ → MvPolynomial σ F))

/-- Clip each positive exponent to one and collect coefficients of equal monomials. -/
noncomputable def multilinearization {F σ : Type*} [Field F]
    (q : MvPolynomial σ F) : MvPolynomial σ F :=
  AddMonoidAlgebra.mapDomain
    (fun e : σ →₀ ℕ => e.mapRange (fun k => min k 1) (by simp)) q

/-- The number of supported monomials, after collecting coefficients in a single polynomial. -/
noncomputable def monomialSize {F σ : Type*} [Field F] (q : MvPolynomial σ F) : ℕ :=
  q.support.card

/-- The ordinary certificate identity, including the Boolean equations. -/
noncomputable def IsRefutation {F σ ι : Type*} [Field F] [Fintype σ] [Fintype ι]
    (p r : ι → MvPolynomial σ F) (s : σ → MvPolynomial σ F) : Prop :=
  (∑ i, r i * p i) + (∑ j, s j * booleanPolynomial F j) = 1

/-- Maximum degree of an individual summand product; zero and empty maxima have degree zero. -/
noncomputable def refutationDegree {F σ ι : Type*} [Field F] [Fintype σ] [Fintype ι]
    (p r : ι → MvPolynomial σ F) (s : σ → MvPolynomial σ F) : ℕ := by
  classical
  exact max (Finset.univ.sup fun i => (r i * p i).totalDegree)
    (Finset.univ.sup fun j => (s j * booleanPolynomial F j).totalDegree)

/-- Expanded monomial-pair count before cancellation within or between summand products. -/
noncomputable def refutationSize {F σ ι : Type*} [Field F] [Fintype σ] [Fintype ι]
    (p r : ι → MvPolynomial σ F) (s : σ → MvPolynomial σ F) : ℕ :=
  (∑ i, monomialSize (r i) * monomialSize (p i)) +
    (∑ j, 2 * monomialSize (s j))

/-- The certificate identity in the quotient by the Boolean ideal, with no Boolean summands. -/
noncomputable def IsMultilinearRefutation {F σ ι : Type*} [Field F] [Fintype ι]
    (p r : ι → MvPolynomial σ F) : Prop :=
  (∑ i, Ideal.Quotient.mk (booleanIdeal F σ) (r i * p i)) = 1

/-- Maximum total degree of the multilinearized summand products. -/
noncomputable def multilinearDegree {F σ ι : Type*} [Field F] [Fintype ι]
    (p r : ι → MvPolynomial σ F) : ℕ := by
  classical
  exact Finset.univ.sup fun i => (multilinearization (r i * p i)).totalDegree

/-- Expanded monomial-pair count using multilinear representatives of both factors.
Pairs remain separate even when their squarefree products coincide or cancel. -/
noncomputable def multilinearSize {F σ ι : Type*} [Field F] [Fintype ι]
    (p r : ι → MvPolynomial σ F) : ℕ :=
  ∑ i, monomialSize (multilinearization (r i)) * monomialSize (multilinearization (p i))

/-- A positive literal contributes `1 - X`, a negative literal `X`; the empty clause gives `1`. -/
noncomputable def clausePolynomial (F : Type*) [Field F] {σ : Type*}
    (label : ℕ → σ) (c : CNFClause) : MvPolynomial σ F :=
  (c.map fun lit => if lit.2 then 1 - X (label lit.1) else X (label lit.1)).prod

/-- Clause polynomials indexed by their positions in the existing list-based CNF formula. -/
noncomputable def clauseEquations (F : Type*) [Field F] {σ : Type*}
    (label : ℕ → σ) (φ : CNF) (i : Fin φ.length) : MvPolynomial σ F :=
  clausePolynomial F label (φ.get i)

/-- The Nullstellensatz proof system for finite polynomial systems over any field.
An ordinary certificate expresses `1` as a sum of equation multiples and Boolean-equation
multiples, and exists exactly when there is no common zero with coordinates in `{0, 1}`.
Its degree and size are `refutationDegree` and `refutationSize`: maximum individual-product
total degree and expanded monomial-pair count before cancellation, respectively.

The multilinear variant is the identity in the Boolean quotient, equivalently the identity
with each product multilinearized. Its measures are `multilinearDegree` and
`multilinearSize`; every ordinary certificate gives such a certificate with no larger measures.
Clause polynomials vanish exactly on satisfying Boolean assignments, reading `1` as true.
For the CNF instance, labels must distinguish variables occurring in the formula; no
restriction is imposed on unused indices. Finite variable and equation index types implement
the finite families in the sources. Empty maxima and the zero polynomial have degree zero.
These sizes count monomials, rather than bits in a polynomial encoding.

Sources: S. F. de Rezende, J. Nordström, O. Meir, and R. Robere,
*Nullstellensatz size-degree trade-offs from reversible pebbling*, CCC 2019,
https://doi.org/10.4230/LIPIcs.CCC.2019.18; arXiv:2001.02481v1, §2.1,
(2.1), (2.2), and (2.4). C. Berkholz,
*The relation between polynomial calculus, Sherali-Adams, and sum-of-squares proofs*,
STACS 2018, https://doi.org/10.4230/LIPIcs.STACS.2018.11, §2.1. -/
public theorem_wanted nullstellensatz_proof_system
    (F σ ι : Type*) [Field F] [Fintype σ] [Fintype ι] (p : ι → MvPolynomial σ F) :
    ((∃ (r : ι → MvPolynomial σ F) (s : σ → MvPolynomial σ F), IsRefutation p r s) ↔
      ¬ ∃ v : σ → Bool, ∀ i, eval (fun j => if v j then (1 : F) else 0) (p i) = 0) ∧
    (∀ r : ι → MvPolynomial σ F, IsMultilinearRefutation p r ↔
      (∑ i, multilinearization (r i * p i)) = 1) ∧
    (∀ (r : ι → MvPolynomial σ F) (s : σ → MvPolynomial σ F), IsRefutation p r s →
      IsMultilinearRefutation p r ∧
      multilinearDegree p r ≤ refutationDegree p r s ∧
      multilinearSize p r ≤ refutationSize p r s) ∧
    (∀ (label : ℕ → σ) (c : CNFClause) (v : σ → Bool),
      eval (fun j => if v j then (1 : F) else 0) (clausePolynomial F label c) = 0 ↔
        ∃ (x : ℕ) (b : Bool), (x, b) ∈ c ∧ v (label x) = b) ∧
    (∀ (label : ℕ → σ) (φ : CNF),
      Set.InjOn label {x | ∃ c ∈ φ, ∃ b : Bool, (x, b) ∈ c} →
      ((∃ (r : Fin φ.length → MvPolynomial σ F) (s : σ → MvPolynomial σ F),
        IsRefutation (clauseEquations F label φ) r s) ↔ ¬ CNFSat φ))

end WantedExt.Logic.NullstellensatzWanted
