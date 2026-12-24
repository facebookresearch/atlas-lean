# A separating series along a hull-fixed compact exhaustion

Let $U\subseteq\mathbb C^n$ be a holomorphically convex domain (dropping $U \ne \mathbb C^n$ is derived here). Suppose $K_1\subsetneq K_2\subsetneq\cdots$ are nonempty compact subsets of $U$, each equal to its holomorphic hull relative to $U$, and every compact subset of $U$ is contained in some $K_j$. Fix $p_1\in K_1$ and $p_j\in K_j\setminus K_{j-1}$ for $j\ge2$ (dropping convergence $p_j\to q\in\partial U$ is derived here). Here the hull of $K$ consists of those $z\in U$ satisfying $|h(z)|\le\sup_K|h|$ for every holomorphic $h$ on $U$.

There are holomorphic $f_j$ on $U$, starting with $f_1=1$, such that for $j\ge2$,

$$\sup_{K_{j-1}}|f_j|\le 2^{-j},\qquad |f_j(p_j)|\ge j+\left|\sum_{k<j}f_k(p_j)\right|.$$

Their series converges uniformly on compact subsets of $U$ to a holomorphic $f$ with $|f(p_j)|\ge j-1$. In particular its modulus tends to infinity along the chosen sequence. The exhaustion and sequence are given; no simultaneous blow-up at all boundary points is asserted.

## Depends on

- [Pseudoconvex domains](../pseudoconvex-domains/is-pseudoconvex-domain.md): use the formulation in terms of holomorphic hulls of compact sets in the domain.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): each exhaustion stage is compact and the stages are cofinal among compact subsets of the domain.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the chosen sequence approaches the specified boundary point.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): the bound on a stage is the supremum of the pointwise moduli there.

## Proof depends on

- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): at step $j$ the point $p_j$ lies outside the hull of $K_{j-1}$. Take a holomorphic test $h$ with $|h(p_j)|>\sup_{K_{j-1}}|h|$, and set $q=\sup_{K_{j-1}}|h|/|h(p_j)|<1$. Write $B=j+\left|\sum_{k<j}f_k(p_j)\right|$. Since $q^N\to0$ (the terms of a convergent geometric series tend to zero), choose $N\ge1$ with $Bq^N\le2^{-j}$. Then $f_j=B(h/h(p_j))^N$ works, also when $q=0$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): on $K_j$ each later term $f_k$, $k>j$, is bounded by $2^{-k}$ because $K_j\subseteq K_{k-1}$. The tail therefore converges uniformly on $K_j$. Cofinality gives uniform convergence on every compact subset.
- [Weierstrass convergence theorem in several variables](differentiable-on-of-tendsto-locally-uni.md): each point of the open domain has a closed ball in $U$ as a neighborhood. Uniform convergence there gives locally uniform convergence, so the limit of the holomorphic partial sums is holomorphic.
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): at $p_j$ the sum of the moduli of all terms after $j$ is at most $\sum_{k>j}2^{-k}=2^{-j}$. The reverse triangle inequality, first subtracting the earlier and then the later terms, gives $|f(p_j)|\ge j-2^{-j}\ge j-1$. The same estimate with $f_1=1$ holds at $p_1$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=101), v4.5 (December 9, 2026), §2.6, proof of Theorem 2.6.3, implication (iii) to (i), printed p. 101; Definition 2.6.1 (relative hull), p. 98. The existence of the individual separating functions with the displayed small and large bounds is posed as an exercise in [Exercise 2.6.14, p. 102](https://www.jirka.org/scv/scv.pdf#page=102). The normalized powers above verify that step; the compact convergence and the boundary-sequence bound are computed in the proof.
