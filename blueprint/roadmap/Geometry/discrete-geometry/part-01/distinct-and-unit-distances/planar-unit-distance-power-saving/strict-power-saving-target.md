# Is there a power saving over the four-thirds planar unit-distance bound?

For each natural number $n$, let $u(n)$ be the supremum of the numbers of unordered pairs at distance exactly one in $n$-point subsets of the Euclidean plane. This is the statement that there exist real numbers $C\gt 0$ and $1\le\beta\lt 4/3$ such that $u(n)\le Cn^\beta$ for every $n$, including $0$ and $1$. The same $C,\beta$ work for all $n$.

Huang writes that "The best known upper bound, $O(n^{4/3})$, was proved by Spencer et al. in 1984 (4), with a subsequent shorter proof by Székely (5)" (section "The Erdős Unit Distance Conjecture"). A 2026 preprint claims a proof of the statement: OpenAI, "A power saving for planar unit distances", states as its Theorem 1.1 "There are absolute constants $0 \lt C \lt \infty$ and $1 \le \beta \lt \frac{4}{3}$ such that $u(n) \le Cn^\beta$ for every nonnegative integer $n$" (Section 1).

Huang also writes that Erdős "conjectured the upper bound $n^{1+o(1)}$" and that "The OpenAI proof (6) refuted the conjecture by showing that there exists an absolute constant $\delta\gt 0$ such that $u(n)\ge n^{1+\delta}$ for infinitely many positive integers $n$" (section "The Erdős Unit Distance Conjecture"); see [Erdős's unit distance conjecture is false](../erdos-unit-distance-conjecture-false.md).

## Depends on

- [Number of unit distances](../unit-dist-num.md)
- [Ordered and unordered unit-distance counts](../ordered-and-unordered-unit-distance-counts.md)
- The size-indexed supremum of the unordered count.

## Proof depends on

A plan for a statement that no refereed source proves.

- Establish a strict power saving, not merely a better constant in the classical bound.

## Expansion

A plan for a statement that no refereed source proves.

Count unordered pairs, each pair at distance $1$ once. Isolate the estimate that supplies an exponent strictly below $4/3$. This is neither the existing classical upper bound nor the negation of a subpower conjecture.

The [folder roadmap](README.md#what-the-preprints-route-would-need) separates the September 2026 preprint's reductions, height-weighted extraction, and algebraic obstruction. Check that the claimed estimates are uniform over all retained edges and rectangles, and that the final argument yields one absolute exponent gap for all $n$. In particular, the classical [incidence bound for points and unit circles](point-unit-circle-incidences.md) does not itself give this exponent gap.

## Sources

- Y. Huang, "Autonomous disproofs of the Erdős unit distance conjecture with GPT-5.5 Pro", *Proceedings of the National Academy of Sciences of the United States of America* 123(44) (2026), e2621541123, section "The Erdős Unit Distance Conjecture", <https://doi.org/10.1073/pnas.2621541123> (PMC13732072); its reference 4 is J. Spencer, E. Szemerédi and W. T. Trotter, "Unit distances in the Euclidean plane" (1984).
- L. A. Székely, "Crossing Numbers and Hard Erdős Problems in Discrete Geometry", *Combinatorics, Probability and Computing* 6(3) (1997), 353–358, <https://doi.org/10.1017/S0963548397002976>, Theorem 4 (p. 354) and its proof (p. 355), [university copy](https://www.math.tau.ac.il/~michas/szekely.pdf). This source proves the classical exponent $4/3$, not a strict saving.
- OpenAI, "A power saving for planar unit distances", preprint, September 23, 2026, Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-planar-unit-distances-September-23-2026/paper.pdf>.
