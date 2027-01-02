# Multiple reachability for linear dynamical systems is undecidable in dimension 10

**Theorem (Karimov, Kelmendi, Ouaknine and Worrell).** No algorithm decides the [Multiple Reachability Problem](multiple-reachability-problem.md) in dimension $10$ with multiplicity fixed at $9$, even when the target is a hyperplane.

The input consists of a rational $10 \times 10$ matrix $M$ and semialgebraic sets $S,T \subseteq \mathbb{R}^{10}$ given by Boolean combinations of polynomial inequalities with rational coefficients. The question is whether some row vector $p \in S$ satisfies

$$
\bigl|\{pM^n : n = 0,1,2,\ldots\} \cap T\bigr| \ge 9 .
$$

The nine points must be distinct, not just the times at which the orbit visits them.

## Remarks

The source's claims beyond the statement above.

- At multiplicity one, ordinary reachability includes the point-to-hyperplane formulation of the [Skolem problem](../../../../../NumberTheory/linear-recurrences/recurrence-theory/the-skolem-problem.md), reported as open in Section I of arXiv:2403.06515v2 (not read; unverified).
- The matrices in the undecidability construction are not diagonalizable, Section III of arXiv:2403.06515v2 (not read; unverified).
- In dimension two the problem is decidable for rotations, and also for arbitrary matrices when the target is a half-plane, Theorem I.2 of arXiv:2403.06515v2 (not read; unverified).

## Depends on

- [The Multiple Reachability Problem](multiple-reachability-problem.md)
- [Semialgebraic set](../../../../../Logic/model-theory/wilkie-s-conjecture/is-semialgebraic.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of zeros in nine distinct positive integers](nine-distinct-positive-integer-zeros-undecidable.md)
- [Distinct positive Diophantine coordinates correspond to hyperplane hitting times](diophantine-roots-as-hyperplane-hits.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Quantifier elimination yields quantifier-free formulas](../../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)
- [Quantifier elimination preserves truth](../../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)

## Expansion

The fixed bound calls for [Jones's nine-unknown theorem](../../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md) in the arithmetic prerequisites. The [variant with a variable number of unknowns](distinct-positive-integer-zeros-undecidable.md) is a separate result.

For $k$ unknowns, the [algebraic-source case](multiple-reachability-in-dimension-19.md) and this case share the recurrence and matrix prerequisites and the step from positive hitting times to orbits that start at time zero. This case also needs a page on effective projection to a semialgebraic source in dimension $k+1$, with rational coefficients: effective real quantifier elimination removes the last $k$ coordinates $y_1,\ldots,y_k$ of the algebraic source, and the companion matrix acts on the remaining $k+1$ samples. Its specification must include computability on finite descriptions, a proof that the projection preserves the number of target points on each orbit, and the equivalence between a zero in $k$ distinct positive integers and $k$ distinct target points on one orbit. For $k=9$ the two dimensions are $2k+1=19$ and $k+1=10$.

## Sources

- Toghrul Karimov, Edon Kelmendi, Joël Ouaknine and James Worrell, [*Multiple reachability in linear dynamical systems*][karimov2025multiple], in *2025 40th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS)*, IEEE, 2025, pp. 651–663, <https://doi.org/10.1109/LICS65433.2025.00055>; numbering from arXiv:2403.06515v2, the problem in Section I, Theorems I.1 and I.2, Problem III.1, Propositions III.2 and III.3 and Theorem III.6 (not read; unverified).

[karimov2025multiple]: https://arxiv.org/abs/2403.06515v2
