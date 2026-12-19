# Abo Khamis-Ngo-Re-Rudra: joins via geometric resolution (Tetris)

Recasting joins as covering the space of tuples by dyadic gap boxes, Tetris attains the fractional hypertree-width bound when preloaded with consistent gap boxes and, without preloading, runs in time near-linear in a box certificate for treewidth-one queries.

**Theorem (Abo Khamis, Ngo, Ré and Rudra, 2016).** Let $Q$ be a natural join query over $n$ attributes with domains $\{0, \dots, 2^d - 1\}$. Each input relation $R$ is given, through its indexes, by a set $B(R)$ of dyadic *gap boxes* whose union is the complement of $R$; let $B$ be the union of the $B(R)$, so that $Q(D)$ is the set of points covered by no box of $B$ (the box cover problem BCP). A *box certificate* $\mathcal C$ is a smallest subset of the available boxes $B$ covering the same points as $B$. Let $N$ be the number of input tuples, $Z = \lvert Q(D) \rvert$, $\mathrm{fhtw}$ the fractional hypertree width of $Q$ and $\mathrm{tw}(H(B))$ the treewidth of the hypergraph of the supports of the boxes; $\tilde O$ hides factors polylogarithmic in $N$ and polynomial in $d$, and factors depending only on $n$. A global attribute order (GAO) fixes the order of resolution along dimensions; Tetris-Preloaded starts with all boxes of $B$ in its knowledge base, Tetris-Reloaded loads boxes from $B$ only when needed.

1. (Theorem 4.6) There is a GAO $\sigma$ such that, if every $B(R)$ is $\sigma$-consistent (as given by indexes ordered consistently with $\sigma$), Tetris-Preloaded with $\sigma$ computes $Q(D)$ in time $\tilde O(N^{\mathrm{fhtw}} + Z)$.
2. (Theorem 4.7) If $\mathrm{tw}(H(B)) = 1$, Tetris-Reloaded with an attribute order of elimination width $1$ solves BCP in time $\tilde O(\lvert \mathcal C \rvert + Z)$.
3. (Theorem 4.9) If $\mathrm{tw}(H(B)) = w$, Tetris-Reloaded with an attribute order of elimination width $w$ solves BCP in time $\tilde O(\lvert \mathcal C \rvert^{w+1} + Z)$.
4. (Theorem 4.11 and Theorem 5.5) For every $n \ge 2$, an enhancement of Tetris solves BCP in $n$ dimensions in time $\tilde O(\lvert \mathcal C \rvert^{n/2} + Z)$; and for every $n \ge 3$ there is a BCP instance in $n$ dimensions on which every algorithm performing geometric resolutions, as defined in the paper, needs $\Omega(\lvert \mathcal C \rvert^{n/2})$ resolutions.

## Expansion

Tetris maintains a knowledge base of boxes known to contain no output and repeatedly asks for a point not yet covered; if no input gap box covers it the point is output, otherwise covering boxes are combined by geometric resolution, the box analogue of propositional resolution, along the order of attributes, and resolvents are cached. For item 1 the preloaded knowledge base and $\sigma$-consistency let one charge resolutions to fractional edge covers of the bags of an optimal fractional hypertree decomposition; without consistency (arbitrary indexes, such as dyadic trees in other orders) this charging fails, which is why the certificate-based results use Tetris-Reloaded. For items 2 and 3, elimination width $w$ bounds the number of distinct resolvents that can be generated from certificate boxes, giving $\lvert \mathcal C \rvert^{w+1}$, and a sharper analysis gives the linear bound for $w = 1$. The lower bound in item 4 is a volume argument specific to geometric resolution: it is not a lower bound for arbitrary algorithms.

Key unstated prerequisites needed before this node is ready for formalization:

- Dyadic boxes, gap boxes from indexes, $\sigma$-consistency and the box cover formulation of joins.
- Geometric resolution, global attribute orders and the Preloaded and Reloaded variants of Tetris.
- Box certificates, elimination width and the charging arguments relating resolutions to certificate size and fractional hypertree width.

## Depends on

- [Worst-case optimal join algorithms (Generic-Join, NPRR, Leapfrog Triejoin)](../../join-processing/worst-case-optimal-join-algorithms.md)
- [Fractional hypertree decompositions and width](../fractional-hypertree-decompositions-and-width.md)

## Proof depends on

- [Worst-case optimal join algorithms (Generic-Join, NPRR, Leapfrog Triejoin)](../../join-processing/worst-case-optimal-join-algorithms.md)
- [Fractional hypertree decompositions and width](../fractional-hypertree-decompositions-and-width.md)
- [Treewidth of a conjunctive query](../treewidth-of-a-conjunctive-query.md)
- [AGM output-size bound for join queries](../../join-processing/agm-output-size-bound-for-join-queries.md)

## Sources

- M. Abo Khamis, H. Q. Ngo, C. Ré and A. Rudra, "Joins via geometric resolutions: worst case and beyond", ACM Transactions on Database Systems 41(4) (2016), Article 22, [doi:10.1145/2967101](https://doi.org/10.1145/2967101) (the fractional hypertree width bound, the certificate-based bounds for bounded treewidth and the bounds for the box cover problem).
- M. Abo Khamis, H. Q. Ngo, C. Ré and A. Rudra, "Joins via geometric resolutions: worst-case and beyond", arXiv version of the paper above, [https://arxiv.org/abs/1404.0703](https://arxiv.org/abs/1404.0703) (Theorem 4.6, Theorem 4.7, Theorem 4.9, Theorem 4.11 and Theorem 5.5).
