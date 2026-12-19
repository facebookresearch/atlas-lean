# Slice zeros fill the auxiliary holomorphic graph

Let $U\subseteq\mathbb C^n$ be a domain with $n\ge 2$, and let $f:U\to\mathbb C$ be holomorphic and not identically zero. Write $N=\{z\in U:f(z)=0\}$ and fix $p=(p',p_n)\in N$, where $z=(z',z_n)\in\mathbb C^{n-1}\times\mathbb C$.

Let $k\ge 1$ be the least total order of a mixed holomorphic partial derivative of $f$ that is nonzero somewhere on $N$. Suppose $h$ is a mixed holomorphic partial derivative of $f$ of total order $k-1$ (with $h=f$ for $k=1$), vanishing on $N$ and satisfying $(\partial h/\partial z_n)(p)\ne 0$. Let $z_n=g(z')$ be the unique local holomorphic graph solving $h=0$ near $p$.

There are open neighborhoods $V$ of $p'$ and $W$ of $p_n$ with $V\times W\subseteq U$ and $g:V\to W$ such that

$$
N\cap(V\times W)=\{(z',g(z')):z'\in V\}.
$$

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain is a nonempty connected open set.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): all derivatives are complex derivatives.
- [Exponent Of](../rings-of-convergent-power-series/exponent-of.md): the total order counts all coordinate differentiations, including repetitions.
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): use a product neighborhood in the given coordinates.
- [A holomorphic zero set as a graph in prescribed coordinates](a-holomorphic-zero-set-as-a-graph-in-prescribed-coordinates.md): defines the local graph $g$ of $h=0$; use it for $h$, not for $f$.

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): evaluate the analytic iterated derivative on the coordinate vectors. Thus $h$ is holomorphic, including $h=f$ for $k=1$, before applying the holomorphic implicit function theorem.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): use compactness of the boundary circle of a small disc in the last coordinate.
- [Generalized tube lemma for a product of two compact sets](../../../../Topology/compactness/generalized-tube-lemma.md): keep the strict boundary comparison uniform for $z'$ near $p'$.
- [Rouché's theorem on a disc](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md): compare a nearby slice of $f$ with the slice through $p$ to retain a zero in the disc.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=15), version 4.5 (December 9, 2026), §1.1, Proposition 1.1.3, p. 15, for real smoothness and holomorphicity of each complex partial derivative. Apply the proposition repeatedly for mixed partials.
- Mathlib, [`AnalyticOnNhd.iteratedFDeriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L285-L288) for analyticity of the iterated derivative.
- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=42), version 4.5 (December 9, 2026), §1.6, proof of Theorem 1.6.2, printed p. 42, from the choice of the order and the auxiliary equation through the final paragraph comparing the two zero sets on vertical slices. For the unique local graph see [§1.3, Theorem 1.3.8, p. 32](https://www.jirka.org/scv/scv.pdf#page=32).
