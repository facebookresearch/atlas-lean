# A degree bound for polynomial curves through nonproper values

Let $f=(f_1,\ldots,f_m):\mathbb C^n\to\mathbb C^m$ be a generically finite polynomial map of degree $d=\max_i\deg f_i$, where each component has its total degree. Here generic finiteness is taken over the closure of the image. Write $S_f\subseteq\mathbb C^m$ for the set of target points $y$ for which there is no neighborhood $U$ of $y$ over which the restriction $f^{-1}(U)\to U$ is proper. In the complex topology, proper means that the inverse image of each compact subset is compact.

For every $y\in S_f$ there are polynomials $\gamma_1,\ldots,\gamma_m\in\mathbb C[t]$, not all constant, such that the map $\gamma=(\gamma_1,\ldots,\gamma_m)$ satisfies

$$
y\in\gamma(\mathbb C)\subseteq S_f,
\qquad \max_i\deg\gamma_i\le d-1.
$$

The degree bound is on the parametrization of a curve through the chosen point, not on the degree of the whole set $S_f$. The point need not lie in the image of $f$. If $S_f$ is empty there is nothing to parametrize.

## Depends on

- [Regular functions](../regular-function.md) describes the coordinate polynomials of a map of affine spaces; the same convention with one source variable gives the degree of a polynomial parametrization (Definition 2.1, v2, p. 2).
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md) gives the compact sets used to define properness, and hence $S_f$.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md) gives the neighborhoods $U$ of $y$, here in the complex topology.

## Proof depends on

- Proposition 3.1 (v2, p. 4), recalled from Jelonek, detects $y\in S_f$ by a sequence $x_k$ escaping to infinity in the source with $f(x_k)\to y$.
- In the proof of Theorem 3.2 (v2, pp. 4–5), the images of the lines from $x_k$ to a fixed point whose image lies outside $S_f$ are given by [Composition of regular functions](../comp.md); rescaling their parameters and taking a limit of normalized coefficient vectors gives a nonconstant polynomial map into $S_f$ through $y$ of degree at most $d$.
- If a limit component retained degree $d$, [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md) would bound the parameters at which the approximating curves hit that fixed image, forcing the limit to hit it too (v2, p. 5).

## Expansion

Formalize the pointwise covering statement with the componentwise degree bound and a nonconstant parametrization at every point of $S_f$. The prerequisites that have no page yet are properness near a target point and the set $S_f$ (Definition 1.1, v2, p. 1), generic finiteness, and the escaping-sequence criterion (Proposition 3.1, v2, p. 4). Proposition 2.2 (v2, pp. 2–3) restates a covering by polynomial curves of bounded degree as a curve through each point.

## Sources

- Zbigniew Jelonek and Michał Lasoń, [*Quantitative properties of the non-properness set of a polynomial map*](https://doi.org/10.1007/s00229-017-0965-0), *Manuscripta Math.* **156** (2018), nos. 3–4, 383–397. Locators refer to [arXiv:1411.5011v2](https://arxiv.org/pdf/1411.5011v2): Definition 1.1, p. 1; Definition 2.1 and Proposition 2.2, pp. 2–3; Proposition 3.1 and Theorem 3.2 with its proof, pp. 4–5.
