# Multiple reachability with an algebraic source is undecidable in dimension 19

**Theorem (Karimov, Kelmendi, Ouaknine and Worrell).** The [Multiple Reachability Problem](multiple-reachability-problem.md) is undecidable in dimension $19$ with multiplicity fixed at $9$, an algebraic source and a hyperplane target.

The input consists of a rational $19 \times 19$ matrix $M$, an algebraic set $S \subseteq \mathbb{R}^{19}$ given by polynomial equations with rational coefficients, and a hyperplane $T \subseteq \mathbb{R}^{19}$ given in the rational semialgebraic input format. No algorithm decides whether there is a row vector $p \in S$ such that

$$
\bigl|\{pM^n : n = 0,1,2,\ldots\} \cap T\bigr| \ge 9 .
$$

The count is of distinct points on a single orbit, including its initial point if that point lies in $T$.

## Depends on

- [The Multiple Reachability Problem](multiple-reachability-problem.md)
- [Semialgebraic set](../../../../../Logic/model-theory/wilkie-s-conjecture/is-semialgebraic.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of zeros in nine distinct positive integers](nine-distinct-positive-integer-zeros-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

For $k$ unknowns, the remaining prerequisites are the common linear recurrence for univariate polynomials of degree $k$, its matrix representation and the algebraic source in dimension $2k+1$ with a fixed hyperplane target. The reduction needs a computable map on inputs and a correctness statement in both directions between a zero in $k$ distinct positive integers and $k$ distinct target points on one orbit.

## Sources

- Toghrul Karimov, Edon Kelmendi, Joël Ouaknine and James Worrell, [*Multiple reachability in linear dynamical systems*][karimov2025multiple], in *2025 40th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS)*, IEEE, 2025, pp. 651–663, <https://doi.org/10.1109/LICS65433.2025.00055>; numbering from arXiv:2403.06515v2, the problem in Section I, Theorem I.1, Problem III.1, Propositions III.2 and III.3 and Theorem III.6 (not read; unverified).

[karimov2025multiple]: https://arxiv.org/abs/2403.06515v2
