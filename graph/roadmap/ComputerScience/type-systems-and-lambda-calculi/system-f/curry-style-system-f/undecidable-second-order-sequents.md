# Undecidability of second-order intuitionistic sequents with implication and universal quantification

Take formulas built from propositional variables using only $\to$ and $\forall$.
Given a finite set $\Gamma$ of such formulas and another such formula $B$, it is
undecidable whether $\Gamma\vdash B$ in the corresponding fragment of
second-order intuitionistic propositional logic.
Only the assumption, implication and universal quantifier rules are used, and
universal elimination may substitute any formula of the fragment.

Use the binary input convention of [System F inhabitation with assumptions](inhabitation-with-assumptions.md),
reading type variables as propositional variables and taking $\Gamma$ to be the
set of entries of the assumption list. The list may be empty. No multi-stack
machine decides this predicate on natural numbers, with malformed codes rejected.

## Depends on

- [Second-order intuitionistic propositional logic](second-order-intuitionistic-propositional-logic.md)
- [System F inhabitation with assumptions](inhabitation-with-assumptions.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Curry–Howard correspondence for second-order propositional logic](curry-howard-correspondence-for-second-order-logic.md)
- [System F inhabitation with assumptions is undecidable](undecidable-inhabitation-with-assumptions.md)

## Sources

- A. Dudenhefner and J. Rehof, [*A Simpler Undecidability Proof for System F Inhabitation*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol130-types2018/LIPIcs.TYPES.2018.2/LIPIcs.TYPES.2018.2.pdf), TYPES 2018, LIPIcs 130 (2019), §2, pp. 2:2–2:3, opening paragraph, Definitions 1, 4 and 5, Problem 6 and Proposition 7, for the fragment and the sequent interpretation of inhabitation; §3, Theorems 19 and 27, and §4, p. 2:10, for undecidability. The coding and choice of machine are conventions for stating the decision problem.
