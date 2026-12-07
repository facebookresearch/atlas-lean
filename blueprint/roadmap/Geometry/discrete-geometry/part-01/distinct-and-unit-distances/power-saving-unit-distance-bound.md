# Is there a power saving over the four-thirds planar unit-distance bound?

For each natural number $n$, let $u(n)$ be the supremum of the numbers of unordered pairs at distance exactly one in $n$-point subsets of the Euclidean plane. This is the statement that there exist real numbers $C\gt 0$ and $1\le\beta\lt 4/3$ such that $u(n)\le Cn^\beta$ for every $n$, including $0$ and $1$. The same $C,\beta$ work for all $n$.

Huang writes that "The best known upper bound, $O(n^{4/3})$, was proved by Spencer et al. in 1984 (4), with a subsequent shorter proof by Székely (5)" (section "The Erdős Unit Distance Conjecture"). A 2026 preprint claims a proof of the statement: OpenAI, "A power saving for planar unit distances", states as its Theorem 1.1 "There are absolute constants $0 \lt C \lt \infty$ and $1 \le \beta \lt \frac{4}{3}$ such that $u(n) \le Cn^\beta$ for every nonnegative integer $n$" (Section 1).

Huang also writes that Erdős "conjectured the upper bound $n^{1+o(1)}$" and that "The OpenAI proof (6) refuted the conjecture by showing that there exists an absolute constant $\delta\gt 0$ such that $u(n)\ge n^{1+\delta}$ for infinitely many positive integers $n$" (section "The Erdős Unit Distance Conjecture"); see [Erdős's unit distance conjecture is false](erdos-unit-distance-conjecture-false.md).

## Depends on

- [Number of unit distances](unit-dist-num.md)
- [Ordered and unordered unit-distance counts](ordered-and-unordered-unit-distance-counts.md)
- The size-indexed supremum of the unordered count.

## Proof depends on

A plan for a statement that no refereed source proves.

- Establish a strict power saving, not merely a better constant in the classical bound.

## Expansion

A plan for a statement that no refereed source proves.

Count unordered pairs, each pair at distance $1$ once. Isolate the estimate that supplies an exponent strictly below $4/3$. This is neither the existing classical upper bound nor the negation of a subpower conjecture.

**An equivalent degree-tail target.** Let $P$ be a set of $n$ points, let $d_P(p)$ count the points of $P$ at distance $1$ from $p$, and write $u(P)$ for the number of unordered unit-distance pairs in $P$. For $n\ge2$ set

$$
N_k(P)=\#\{p\in P:d_P(p)\ge k\},\qquad T(P)=\max_{1\le k\le n-1} kN_k(P).
$$

For $n=0,1$ set $T(P)=0$. For $n\ge2$, the degree-sum formula gives $2u(P)=\sum_{p\in P}d_P(p)$. Counting each vertex of degree $d_P(p)$ once in each of its first $d_P(p)$ tails also gives $\sum_{p\in P}d_P(p)=\sum_{k=1}^{n-1}N_k(P)$. Thus

$$
T(P)\le 2u(P)\le T(P)H_{n-1},\qquad H_{n-1}=\sum_{k=1}^{n-1}\frac1k.
$$

For the first inequality each of the $N_k(P)$ vertices counted at level $k$ contributes at least $k$ to the degree sum. For the second, $N_k(P)\le T(P)/k$ at every level. Consequently a bound $T(P)\le Cn^\beta$, uniform in $P$ for some $C\gt0$ and $1\le\beta\lt4/3$, is equivalent to a strict power saving for $u(n)$. One direction uses $T(P)\le2u(P)\le2u(n)$. In the other direction, $H_{n-1}\le1+\log n$ can be absorbed in $O(n^\eta)$ for any fixed $0\lt\eta\lt4/3-\beta$, leaving the exponent $\beta+\eta\lt4/3$. The empty and singleton sets have no unit-distance pairs. This reduction does not give the required degree-tail bound.

## Sources

- Y. Huang, "Autonomous disproofs of the Erdős unit distance conjecture with GPT-5.5 Pro", *Proceedings of the National Academy of Sciences of the United States of America* 123(44) (2026), e2621541123, section "The Erdős Unit Distance Conjecture", <https://doi.org/10.1073/pnas.2621541123> (PMC13732072); its reference 4 is J. Spencer, E. Szemerédi and W. T. Trotter, "Unit distances in the Euclidean plane" (1984).
- Mathlib, `SimpleGraph.sum_degrees_eq_twice_card_edges`, [degree-sum formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/DegreeSum.lean#L99-L102). The rest of the reduction is the finite tail count above.
- OpenAI, "A power saving for planar unit distances", preprint, September 23, 2026, Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-planar-unit-distances-September-23-2026/paper.pdf>.
