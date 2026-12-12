# Undecidability of least-squares fix existence

Given a finite database instance $D$ satisfying its rigid primary keys and a set $IC$ of extended linear denials and complex, filtering, multi-attribute, single-relation aggregation constraints, there is no algorithm that decides for every such input whether $D$ has a least-squares fix with respect to $IC$. The fixable attributes are integers, the other values are preserved, and distance is the sum of squared changes with unit weights. Both $D$ and $IC$ vary; this is the problem $\mathit{NE}$ of Definition 3(d), not the fixed-constraint problem $\mathit{NE}(IC)$ of Definition 3(c).

## Proof sketch

Bertossi, Bravo, Franconi and Lopatenko reduce the existence of an integer solution of a Diophantine equation to $\mathit{NE}$. Their reduction preserves both yes- and no-instances. Thus a decision procedure for $\mathit{NE}$ would decide Hilbert’s tenth problem over the integers. The cited arithmetic result is for arbitrary input equations; the graph also records the stronger result for a class with bounded degree and number of unknowns.

## Expansion

An exact input syntax for the source’s word “complex” is the [constraint-language obligation](aggregation-language.md). The construction to check for that language is the [Diophantine reduction](diophantine-reduction.md).

## Depends on

- [Least-squares fixes and the existence problems](../least-squares-fixes-of-numerical-databases.md)
- [The aggregation language in Theorem 1](aggregation-language.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The reduction from integer Diophantine solvability](diophantine-reduction.md)
- [Hilbert’s tenth problem over a ring](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integer solvability is undecidable even with eleven unknowns and bounded degree](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z-with-eleven-unknowns.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), §§2–4, Definitions 1–3, Theorem 1 and the paragraph following it, pp. 265–269; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.1, proof of Theorem 1.
- J. Koenigsmann, [*Undecidability in number theory*](https://doi.org/10.1007/978-3-642-54936-6_5), 2014; [arXiv:1309.0441v1](https://arxiv.org/abs/1309.0441v1), §3.3, Corollary 3.7 (integer solvability).
