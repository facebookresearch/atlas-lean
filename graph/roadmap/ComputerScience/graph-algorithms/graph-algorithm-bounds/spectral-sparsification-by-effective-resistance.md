# Spectral sparsification by effective-resistance sampling

There are absolute constants $C>0$ and $N_0$ with the following property. Let $G=(V,E,w)$ be a [connected](../../../GraphTheory/algebraic-graph-theory/part-01/oriented-incidence-matrices/underlying-graph.md) weighted undirected graph with $n=|V|\ge N_0$ and positive edge weights. For each edge $e$, let $R_e$ be the [effective resistance](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance.md) between its endpoints. Given $1/\sqrt n<\varepsilon\le 1$, let $q$ be the least natural number with

$$q\ge \frac{9C^2 n\log n}{\varepsilon^2}.$$

Independently sample $q$ edges with replacement, choosing $e$ with probability

$$p_e=\frac{w_eR_e}{n-1},$$

and add weight $w_e/(qp_e)$ to each sampled edge, adding the contributions when an edge is selected more than once. If $H$ is the resulting weighted subgraph, then $\mathbb E[L_H]=L_G$, and with probability at least $1/2$,

$$(1-\varepsilon)L_G\preceq L_H\preceq(1+\varepsilon)L_G.$$

When $\varepsilon<1$, this says that, with probability at least $1/2$, $H$ is an $\varepsilon$-[spectral approximation](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md) of $G$. The number of samples is $O(n\log n/\varepsilon^2)$.

The proof forms the projection

$$\Pi=W^{1/2}B^{\mathsf T}L_G^+BW^{1/2}.$$

Its diagonal entries are $w_eR_e$, and [Foster's identity](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/sum-mul-effective-resistance.md) normalizes their sum to $n-1$. Sampling edges becomes sampling independent rank-one positive semidefinite matrices whose expectation is $\Pi$. The map $W^{1/2}B^{\mathsf T}$ sends the subspace of vertex vectors orthogonal to the all-ones vector isomorphically onto $\operatorname{im}\Pi$, where concentration controls the sampled quadratic form. Spielman and Srivastava obtain that concentration from their Lemma 5, attributed there to Rudelson and Vershynin, and then apply Markov's inequality.

## Depends on

- [Underlying simple graph of a multigraph](../../../GraphTheory/algebraic-graph-theory/part-01/oriented-incidence-matrices/underlying-graph.md)
- [Weighted Laplacian of a multigraph](../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md)
- [Effective resistance](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance.md)
- [Effective resistance is a potential difference](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance-eq-sub-of-laplacian.md)

## Proof depends on

- [Foster's identity](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/sum-mul-effective-resistance.md)
- [Matrix Chernoff inequality](../../../Probability/concentration-inequalities/matrix-concentration-inequalities/matrix-chernoff.md)

## Expansion

This page becomes ready once a source-supported specialization applies the matrix Chernoff inequality to the $q$ independent rank-one draws with replacement on $\operatorname{im}\Pi$ and transfers that bound back through $W^{1/2}B^{\mathsf T}$, or once the published Lemma 5 and Markov route has been stated with all of its prerequisites.

## Sources

- D. A. Spielman and N. Srivastava, "Graph sparsification by effective resistances", *SIAM Journal on Computing* 40(6):1913–1926, 2011, https://doi.org/10.1137/080734029; read in arXiv:0803.0929v4, whose numbering is used: Section 1.1, the algorithm `Sparsify` and Theorem 1; Section 3, equation (3), Lemmas 3–5, and the proof of Theorem 1.
- J. A. Tropp, "An introduction to matrix concentration inequalities", *Foundations and Trends in Machine Learning* 8(1–2):1–230, 2015, Section 5.1 (the general matrix Chernoff inequality).
