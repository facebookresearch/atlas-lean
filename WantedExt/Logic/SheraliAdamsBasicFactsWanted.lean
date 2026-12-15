/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.SheraliAdams
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth

/-!
# Basic facts about the Sherali–Adams proof system

Three facts about the static Sherali–Adams certificates of
`CSLibExt.Logics.SheraliAdams`: the duality between refutations and the relaxation, what the
relaxation gives at the top level, and the simulation of Resolution by degree.

## Main definitions

* `PseudoExpectation`: a feasible point of the degree-`d` Sherali–Adams relaxation.
* `clausePolynomial`, `cnfHypotheses`: a CNF formula read as Sherali–Adams hypotheses.

## Main statements

* `exists_refutation_iff_isEmpty_pseudoExpectation`: a degree-`d` refutation exists exactly
  when the degree-`d` relaxation is infeasible.
* `exists_boolean_average_of_card_add_le`: from level `n + deg(H)` on, every feasible point of
  the relaxation is an average over Boolean solutions.
* `exists_refutation_degree_le_width_add_two`: a Resolution refutation of width `w` gives a
  Sherali–Adams refutation of degree at most `w + 2`.

All three are stated, not proved.

## Implementation notes

* The degree-`d` relaxation is presented by its feasible points rather than as a polytope in
  the lifted space. A feasible point is a linear functional on polynomials that sends `1` to
  `1` and is nonnegative on every admissible term of degree at most `d`, which are exactly the
  inequalities `E[J_{S,T} · p_i] ≥ 0` the relaxation imposes. "Infeasible" is then
  `IsEmpty (PseudoExpectation H d)`, and the first statement is the duality the page records
  as soundness and completeness.
* "Level `n + deg(P)` equals the integer hull" is stated in the same presentation, as the
  inclusion that carries its content: from that level on, a feasible point is an average of the
  evaluations at Boolean solutions of the hypotheses, with weights summing to one. The reverse
  inclusion, that such an average is feasible at every level, is soundness and is not stated
  here.
* The clause `⋁_{i∈S} x_i ∨ ⋁_{j∈T} ¬x_j` becomes `∑_{i∈S} x_i + ∑_{j∈T} (1 - x_j) - 1 ≥ 0`,
  the encoding the page fixes. Clauses here are lists of literals, as in
  `Cslib.Logic.LegacyPL.CNFClause`, so a repeated literal contributes a repeated summand; that
  changes no satisfying assignment and no width, since width counts distinct literals.
* The Resolution notions are the existing ones: `IsResolutionRefutation` and
  `derivationWidth` of `CSLibExt.Logics.Propositional.CNF.ResolutionWidth`, whose derivations
  admit weakening.
* No size bound accompanies the degree bound: written out, a junta on `k` negative literals
  has `2^k` monomials.
* The page's third fact, on Sherali–Adams with twin variables, is not stated here. It is about
  a different proof system, with a variable `x̄ⱼ` for each `xⱼ`, the axiom `xⱼ + x̄ⱼ - 1 = 0`
  and juntas built from both kinds, in which a junta is a single monomial. That system does
  not exist in this repository, and building it is not a statement about the system defined
  here.

## References

* N. Fleming, P. Kothari and T. Pitassi, *Semialgebraic proofs and efficient algorithm
  design*, Foundations and Trends in Theoretical Computer Science 14(1–2) (2019),
  doi:10.1561/0400000086; numbering of ECCC report TR19-106, revision 3 (2020).
* A. Atserias and J. Ochremiak, *Proof complexity meets algebra*, ACM Transactions on
  Computational Logic 20(1) (2019), doi:10.1145/3265985; numbering of arXiv:1711.07320v2.
-/

@[expose] public section

namespace MathlibExt.Logic.SheraliAdamsBasicFactsWanted

open MvPolynomial Cslib.Logic

universe u

variable {σ : Type u}

/-- **A feasible point of the degree-`d` Sherali–Adams relaxation.** A linear functional on
polynomials, normalized at the constant `1`, that is nonnegative on every admissible term of
degree at most `d`: that is, on `J_{S,T} · p` for every nonnegative junta `J_{S,T}` and every
premise `p` of `H`, of the unit, or of either sign of a Boolean axiom, with
`|S| + |T| + deg(p) ≤ d`.

Source: N. Fleming, P. Kothari and T. Pitassi, *Semialgebraic proofs and efficient algorithm
design*, Found. Trends Theor. Comput. Sci. 14(1–2) (2019), Definition 2.15, p. 26, in the
numbering of ECCC TR19-106 rev. 3, whose Theorem 2.17, p. 26, identifies these functionals with
the feasible points of the relaxation `SA_d(P)` of Definition 2.10, pp. 22–23. -/
structure PseudoExpectation (H : Set (MvPolynomial σ ℝ)) (d : ℕ) where
  /-- The functional, as a linear map on polynomials. -/
  toFun : MvPolynomial σ ℝ →ₗ[ℝ] ℝ
  /-- The functional is normalized at the constant polynomial `1`. -/
  normalized : toFun 1 = 1
  /-- The functional is nonnegative on every admissible term of degree at most `d`. -/
  nonneg : ∀ t : SheraliAdams.Term σ, t.Admissible H → t.degree ≤ d → 0 ≤ toFun t.polynomial

/-- **A clause as a Sherali–Adams hypothesis.** The clause `⋁_{i∈S} xᵢ ∨ ⋁_{j∈T} ¬xⱼ` becomes
the inequality `∑_{i∈S} xᵢ + ∑_{j∈T} (1 - xⱼ) - 1 ≥ 0`, one summand per literal occurrence.

Source: N. Fleming, P. Kothari and T. Pitassi, *Semialgebraic proofs and efficient algorithm
design*, Found. Trends Theor. Comput. Sci. 14(1–2) (2019), §2.2.3.1, p. 39, in the numbering of
ECCC TR19-106 rev. 3, which gives this standard translation. -/
noncomputable def clausePolynomial (C : LegacyPL.CNFClause) : MvPolynomial ℕ ℝ :=
  (C.map fun l ↦ if l.2 then X l.1 else 1 - X l.1).sum - 1

/-- **A CNF formula as Sherali–Adams hypotheses.** One inequality per clause.

Source: N. Fleming, P. Kothari and T. Pitassi, *Semialgebraic proofs and efficient algorithm
design*, Found. Trends Theor. Comput. Sci. 14(1–2) (2019), §2.2.3.1, p. 39, in the numbering of
ECCC TR19-106 rev. 3. -/
noncomputable def cnfHypotheses (φ : LegacyPL.CNF) : Set (MvPolynomial ℕ ℝ) :=
  clausePolynomial '' {C | C ∈ φ}

/-- **Soundness and completeness of the Sherali–Adams relaxation.** For a finite set of
hypotheses over finitely many variables, there is a Sherali–Adams refutation of degree at most
`d` exactly when the degree-`d` Sherali–Adams relaxation is infeasible, that is, when no
normalized linear functional is nonnegative on every admissible term of degree at most `d`.

Source: N. Fleming, P. Kothari and T. Pitassi, *Semialgebraic proofs and efficient algorithm
design*, Found. Trends Theor. Comput. Sci. 14(1–2) (2019), Theorem 2.34, p. 44, in the numbering
of ECCC TR19-106 rev. 3, with derivations and refutations as in its Definitions 2.27 and 2.30,
p. 38. -/
public theorem_wanted exists_refutation_iff_isEmpty_pseudoExpectation
    [Fintype σ] [DecidableEq σ] (H : Finset (MvPolynomial σ ℝ)) (d : ℕ) :
    (∃ ts : List (SheraliAdams.Term σ),
      SheraliAdams.IsRefutation (H : Set (MvPolynomial σ ℝ)) ts ∧
        SheraliAdams.degree ts ≤ d) ↔
      IsEmpty (PseudoExpectation (H : Set (MvPolynomial σ ℝ)) d)

/-- **At the top level every feasible point is an average over Boolean solutions.** From level
`n + deg(H)` on, with `n` the number of variables, every feasible point of the Sherali–Adams
relaxation is an average of the evaluations at Boolean solutions of the hypotheses: there are
nonnegative weights summing to one, carried by the Boolean points satisfying every hypothesis,
whose average reproduces the functional on every polynomial of degree at most that level. This
is the inclusion of the relaxation in the convex hull of the integral points; the other
inclusion is soundness and is not stated here.

Source: N. Fleming, P. Kothari and T. Pitassi, *Semialgebraic proofs and efficient algorithm
design*, Found. Trends Theor. Comput. Sci. 14(1–2) (2019), Corollary 2.26, p. 37, in the
numbering of ECCC TR19-106 rev. 3, which states `SA_{n+deg(P)}(P) = hull_{0,1}(P)` and whose
proof writes every point of the relaxation at that level as a convex combination of its
`{0,1}`-solutions. -/
public theorem_wanted exists_boolean_average_of_card_add_le
    [Fintype σ] [DecidableEq σ] (H : Finset (MvPolynomial σ ℝ)) (d : ℕ)
    (hd : Fintype.card σ + (H.sup fun p ↦ p.totalDegree) ≤ d)
    (E : PseudoExpectation (H : Set (MvPolynomial σ ℝ)) d) :
    ∃ w : (σ → Bool) → ℝ,
      (∀ ρ, 0 ≤ w ρ) ∧
      (∀ ρ, w ρ ≠ 0 → ∀ p ∈ H, 0 ≤ eval (fun i ↦ bit ℝ (ρ i)) p) ∧
      (∑ ρ : σ → Bool, w ρ) = 1 ∧
      ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ d →
        E.toFun q = ∑ ρ : σ → Bool, w ρ * eval (fun i ↦ bit ℝ (ρ i)) q

/-- **Sherali–Adams simulates Resolution in degree.** If an unsatisfiable CNF formula has a
Resolution refutation of width `w`, then its clauses, read as the inequalities
`∑_{i∈S} xᵢ + ∑_{j∈T} (1 - xⱼ) - 1 ≥ 0`, have a Sherali–Adams refutation of degree at most
`w + 2`. No bound on the size of that refutation is claimed.

Source: N. Fleming, P. Kothari and T. Pitassi, *Semialgebraic proofs and efficient algorithm
design*, Found. Trends Theor. Comput. Sci. 14(1–2) (2019), the degree bound of Lemma 2.33,
p. 42, and its proof, pp. 42–43, in the numbering of ECCC TR19-106 rev. 3. -/
public theorem_wanted exists_refutation_degree_le_width_add_two
    (φ : LegacyPL.CNF) (π : List LegacyPL.CNFClause)
    (hπ : LegacyPL.CNF.IsResolutionRefutation φ π) :
    ∃ ts : List (SheraliAdams.Term ℕ),
      SheraliAdams.IsRefutation (cnfHypotheses φ) ts ∧
        SheraliAdams.degree ts ≤ LegacyPL.CNF.derivationWidth π + 2

end MathlibExt.Logic.SheraliAdamsBasicFactsWanted

end
