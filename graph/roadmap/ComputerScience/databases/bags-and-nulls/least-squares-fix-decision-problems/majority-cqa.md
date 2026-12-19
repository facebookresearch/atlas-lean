# Undecidability of majority consistent query answering

Consistent query answering for least-squares fixes under majority semantics is undecidable when the input database $D$ and its flexible integrity constraints $IC$ both vary. Here $D$ is finite, satisfies its rigid primary keys and has integer fixable attributes; $IC$ may contain extended linear denials and complex, filtering, multi-attribute, single-relation aggregation constraints. For a conjunctive query $Q$, a ground tuple is a majority consistent answer if strictly more least-squares fixes of $D$ with respect to $IC$ satisfy $Q$ at that tuple than fail it. A tie does not suffice. The theorem is about the decision problem, not every individual query.

## Proof sketch

Theorem 1 applies Proposition 2 for the majority ground query $\mathit{True}$. In that reduction the proposed label is $\mathrm{no}$; membership in the complement of the target problem detects the existence of a least-squares fix.

## Expansion

A precise decision problem requires the [constraint syntax](aggregation-language.md). Proposition 2 gives the [negative-label reduction](majority-reduction.md) for fixed $IC$; Theorem 1 invokes it with both $D$ and $IC$ as inputs.

## Depends on

- [Least-squares fixes and majority consistent answers](../least-squares-fixes-of-numerical-databases.md)
- [The aggregation language in Theorem 1](aggregation-language.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of least-squares fix existence with variable constraints](fix-existence.md)
- [The majority ground-query reduction](majority-reduction.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), §4, Definition 4(a3), Proposition 2, Theorem 1 and the paragraph following it, pp. 268–269; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.1, proof of Proposition 2.
