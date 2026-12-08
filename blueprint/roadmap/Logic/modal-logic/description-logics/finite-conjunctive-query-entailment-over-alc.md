# Finite conjunctive query entailment over ALC with role cover axioms is undecidable

Whether every finite model of an $\mathcal{ALC}$ TBox extended with role cover axioms satisfies a given Boolean conjunctive query is undecidable; consequently conjunctive query entailment for $\mathcal{ALCSCC}^{++}$ is undecidable.

**Role cover axioms.** $\mathcal{ALC}^{\mathrm{cov}}$ extends $\mathcal{ALC}$ TBoxes by axioms $\mathrm{cov}(r,s)$ for role names $r, s$; an interpretation $\mathcal{I}$ satisfies $\mathrm{cov}(r,s)$ iff $r^{\mathcal{I}} \cup s^{\mathcal{I}} = \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}}$.

**Theorem (Baader, Bednarczyk and Rudolph).**

1. Finite conjunctive query entailment over $\mathcal{ALC}^{\mathrm{cov}}$ TBoxes is undecidable: there is no algorithm that decides, for an $\mathcal{ALC}^{\mathrm{cov}}$ TBox $\mathcal{T}$ and a Boolean conjunctive query $q$, whether every finite model of $\mathcal{T}$ satisfies $q$ (Theorem 25).
2. Conjunctive query entailment for [$\mathcal{ALCSCC}^{++}$](description-logics-with-cardinality-constraints/alcscc-with-global-and-local-cardinality.md) is undecidable (Corollary 26).

Clause 1 gives a very restricted fragment of constant-free, equality-free two-variable first-order logic, extended by conjunctive queries, in which finite query entailment is undecidable. In contrast, conjunctive query entailment for $\mathcal{ALCSCC}$ ABoxes with respect to $\mathcal{ALCSCC}$ ERCBoxes is decidable (Section 7).

## Depends on

- [Concept](../alc-description-logic/concept.md)
- [Interpretation](../alc-description-logic/interpretation.md)
- [Models TBox](../alc-description-logic/models-tbox.md)
- [The description logic ALCSCC++ with global and local cardinality constraints](description-logics-with-cardinality-constraints/alcscc-with-global-and-local-cardinality.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

The reduction is from the looping problem for deterministic Turing machines started on the empty tape (whether its run from the empty tape repeats a configuration, and so, by determinism, runs forever periodically; the source notes that this problem is undecidable). For a machine $\mathcal{M}$ one builds an $\mathcal{ALC}^{\mathrm{cov}}$ TBox $\mathcal{T}$ and a CQ $Q$ such that $\mathcal{M}$ loops iff some finite model of $\mathcal{T}$ does not satisfy $Q$ (Proposition 24); the TBox uses only two variables, no constants and no equality, while the query $Q = \exists x, y, x', y'.\, v(x,y) \wedge h(x,x') \wedge h(y,y') \wedge \bar v(x',y')$ (query (5) of the source) has four variables. Here $\bar v$ is a separate role, and the role cover axiom $\mathrm{cov}(v, \bar v)$ (axiom (6)) makes $\bar v$ hold between any two elements that are not $v$-connected, so $Q$ detects a square that fails to close: $x \to y$ is a $v$-edge and $x \to x'$, $y \to y'$ are $h$-edges, but $x'$ and $y'$ are not $v$-connected. Clause 2 follows because $\mathcal{ALCSCC}^{++}$ subsumes $\mathcal{ALC}^{\mathrm{cov}}$ and has only finite interpretations, so its entailment is finite entailment.

A good expansion links a page for the undecidability of the looping problem for deterministic Turing machines started on the empty tape, which has no page yet, and for Proposition 24.

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and query answering in description logics with global and local cardinality constraints", in *ECAI 2020: 24th European Conference on Artificial Intelligence*, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, doi:10.3233/FAIA200146; read as arXiv:2002.06072v1, <https://arxiv.org/abs/2002.06072v1>: Theorem 25, Corollary 26, Proposition 24 and Sections 6 and 7 of arXiv:2002.06072v1.
