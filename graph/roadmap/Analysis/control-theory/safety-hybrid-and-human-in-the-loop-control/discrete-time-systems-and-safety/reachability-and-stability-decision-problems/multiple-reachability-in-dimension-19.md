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
- [Distinct positive Diophantine coordinates correspond to hyperplane hitting times](diophantine-roots-as-hyperplane-hits.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

For $k$ unknowns, three pages give the [common linear recurrence](polynomial-sampling-recurrence.md) for univariate polynomials of degree $k$, its [matrix representation](polynomial-sample-companion-matrix.md) and the [algebraic source in dimension $2k+1$](diophantine-roots-as-hyperplane-hits.md) with a fixed hyperplane target.

The last of them counts distinct positive hitting times, while an orbit also contains its starting point. With the samples $f_y(0),\ldots,f_y(k)$ of $f_y(X)=\prod_{j=1}^k(X-y_j)$ as first coordinates, that point can lie in the target although no root is positive: for $k=1$ and $F(y)=y$, the zero $y=0$ gives $f_y(0)=0$. So the source here takes the samples $f_y(1),\ldots,f_y(k+1)$ instead. The first coordinate at time $t\ge0$ is then $f_y(t+1)$, and the orbit meets the hyperplane exactly at the times $t$ for which $t+1$ is one of the $y_j$. Different times give different points: the first $k+1$ coordinates at time $t$ are $f_y(t+1),\ldots,f_y(t+k+1)$. If they agreed at two times, the difference of the two shifted polynomials would have degree less than $k$ and $k+1$ zeros. So it would vanish and $f_y$ would be periodic, which a polynomial of degree $k\ge1$ is not.

The reduction still needs a computable map on inputs and a correctness statement in both directions between a zero in $k$ distinct positive integers and $k$ distinct target points on one orbit.

## Sources

- Toghrul Karimov, Edon Kelmendi, Joël Ouaknine and James Worrell, [*Multiple reachability in linear dynamical systems*][karimov2025multiple], in *2025 40th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS)*, IEEE, 2025, pp. 651–663, <https://doi.org/10.1109/LICS65433.2025.00055>; numbering from arXiv:2403.06515v2, the problem in Section I, Theorem I.1, Problem III.1, Propositions III.2 and III.3 and Theorem III.6 (not read; unverified).

[karimov2025multiple]: https://arxiv.org/abs/2403.06515v2
