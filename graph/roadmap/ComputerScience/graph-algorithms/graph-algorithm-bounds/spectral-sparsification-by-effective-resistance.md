# Spectral sparsification by effective-resistance sampling

There are absolute constants $C>0$ and $N_0$ with the following property. Let $G=(V,E,w)$ be a connected loopless weighted multigraph with $n=|V|\ge N_0$ and positive edge weights. For each edge $e$, let $R_e$ be the [effective resistance](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance-eq-sub-of-laplacian.md) between its endpoints. Given $1/\sqrt n<\varepsilon\le 1$, let $q$ be the least natural number with

$$q\ge \frac{9C^2 n\log n}{\varepsilon^2}.$$

Independently sample $q$ edges with replacement, choosing $e$ with probability

$$p_e=\frac{w_eR_e}{n-1},$$

and give each sampled copy of $e$ weight $w_e/(qp_e)$, summing the weights of repeated copies. If $H$ is the resulting weighted multigraph, then $\mathbb E[L_H]=L_G$, and with probability at least $1/2$,

$$(1-\varepsilon)L_G\preceq L_H\preceq(1+\varepsilon)L_G.$$

Equivalently, with probability at least $1/2$, $H$ is an $\varepsilon$-[spectral approximation](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md) of $G$. The number of sampled edge copies is $O(n\log n/\varepsilon^2)$.

The proof forms the projection

$$\Pi=W^{1/2}BL_G^+B^{\mathsf T}W^{1/2}.$$

Its diagonal entries are $w_eR_e$, and [Foster's identity](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/sum-mul-effective-resistance.md) normalizes their sum to $n-1$. Sampling edges becomes sampling independent rank-one positive semidefinite matrices whose expectation is $\Pi$. Concentration on the image of $\Pi$, equivalently the subspace orthogonal to the all-ones vector, controls the sampled quadratic form. Spielman and Srivastava use their Lemma 5, attributed there to Rudelson and Vershynin; the linked Matrix Chernoff inequality supplies the same concentration step for the independent positive semidefinite sum.

## Depends on

- [Weighted Laplacian of a multigraph](../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md)
- [Effective resistance is a potential difference](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance-eq-sub-of-laplacian.md)

## Proof depends on

- [Foster's identity](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/sum-mul-effective-resistance.md)
- [Matrix Chernoff inequality](../../../Probability/concentration-inequalities/matrix-concentration-inequalities/matrix-chernoff.md)

## Sources

- D. A. Spielman and N. Srivastava, "Graph sparsification by effective resistances", *SIAM Journal on Computing* 40(6):1913–1926, 2011, https://doi.org/10.1137/080734029: Section 1.1, the algorithm `Sparsify` and Theorem 1; Section 3, equation (3), Lemmas 3–5, and the proof of Theorem 1.
