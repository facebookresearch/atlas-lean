# Spectral sparsification by effective-resistance sampling

There are absolute constants $C>0$ and $N_0$ with the following property. Let $G=(V,E,w)$ be a finite multigraph without loops (parallel edges are allowed), each edge $e$ joining $e^-$ and $e^+$, with [connected underlying graph](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/oriented-incidence-matrices/underlying-graph.md), $n=|V|\ge N_0$ and positive edge weights $w_e$. For each edge $e$, let $R_e$ be the [effective resistance](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/effective-resistance.md) between its endpoints. Given $1/\sqrt n<\varepsilon\le 1$, let

$$q=\left\lceil\frac{9C^2 n\log n}{\varepsilon^2}\right\rceil.$$

Independently sample $q$ edges with replacement, choosing $e$ with probability

$$p_e=\frac{w_eR_e}{n-1};$$

these numbers sum to $1$ by [Foster's identity](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/sum-mul-effective-resistance.md). Add weight $w_e/(qp_e)$ to each sampled edge, adding the contributions when an edge is selected more than once, and let $H$ be the resulting weighted subgraph on $V$. Let $L_G$ and $L_H$ be the [weighted Laplacians](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md) of $G$ and $H$. Then with probability at least $1/2$,

$$(1-\varepsilon)\,x^{\mathsf T}L_Gx\le x^{\mathsf T}L_Hx\le(1+\varepsilon)\,x^{\mathsf T}L_Gx\qquad\text{for all }x\in\mathbb R^V.$$

The source writes $q=9C^2n\log n/\varepsilon^2$, without rounding. The number of samples is $O(n\log n/\varepsilon^2)$.

## Depends on

- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/spectral-sparsification/spectral-approximation-of-graphs.md)
- [Underlying simple graph of a multigraph](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/oriented-incidence-matrices/underlying-graph.md)
- [Weighted Laplacian of a multigraph](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Effective resistance](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/effective-resistance.md)
- [Foster's identity](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/sum-mul-effective-resistance.md)

## Proof depends on

- [Effective resistance is a potential difference](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/effective-resistance-eq-sub-of-laplacian.md)
- [Rudelson–Vershynin sampling lemma](../../../Probability/concentration-inequalities/matrix-concentration-inequalities/rudelson-vershynin-sampling-lemma.md)
- [Markov's inequality](../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Proof outline

Let $W=\operatorname{diag}(w)$, let $B$ be the $V\times E$ oriented incidence matrix of $G$, $B_{ve}=[v=e^-]-[v=e^+]$, as on the [weighted Laplacian](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md) page, so that $L_G=BWB^{\mathsf T}$, and let $L_G^+$ be the Moore–Penrose pseudoinverse of $L_G$. The proof forms the projection

$$\Pi=W^{1/2}B^{\mathsf T}L_G^+BW^{1/2}.$$

Since $R_e=b_e^{\mathsf T}L_G^+b_e$ for the column $b_e$ of $B$ ([Effective resistance is a potential difference](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/effective-resistance-eq-sub-of-laplacian.md)), the diagonal entries of $\Pi$ are $w_eR_e$. If $e_1,\dots,e_q$ are the sampled edges and $y_i=\Pi(\cdot,e_i)/\sqrt{p_{e_i}}$, then $\Pi S\Pi=\frac1q\sum_{i=1}^q y_iy_i^{\mathsf T}$, where $S$ is the diagonal matrix of the ratios of the weights of $H$ to those of $G$. The $y_i$ are independent, $\mathbb E\,y_iy_i^{\mathsf T}=\Pi$ and $\|y_i\|_2=\sqrt{n-1}$. The [Rudelson–Vershynin sampling lemma](../../../Probability/concentration-inequalities/matrix-concentration-inequalities/rudelson-vershynin-sampling-lemma.md) bounds the expected spectral norm of $\frac1q\sum_{i=1}^q y_iy_i^{\mathsf T}-\Pi$ by $\varepsilon/2$ for $n$ large, and [Markov's inequality](../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md) gives $\|\Pi S\Pi-\Pi\|_2\le\varepsilon$ with probability at least $1/2$. The map $W^{1/2}B^{\mathsf T}$ sends the vertex vectors orthogonal to the all-ones vector isomorphically onto $\operatorname{im}\Pi$, which turns this bound into the quadratic-form inequalities.

## Sources

- D. A. Spielman and N. Srivastava, "Graph sparsification by effective resistances", *SIAM Journal on Computing* 40(6):1913–1926, 2011, https://doi.org/10.1137/080734029; read in arXiv:0803.0929v4, whose numbering is used: Section 1.1, the algorithm `Sparsify` and Theorem 1; Section 2.1; Section 3, equation (3), Lemmas 3–5, and the proof of Theorem 1.
- M. Rudelson and R. Vershynin, "Sampling from large matrices: an approach through geometric functional analysis", *Journal of the ACM* 54(4), Article 21, 2007, https://doi.org/10.1145/1255443.1255449, the source Spielman and Srivastava give for their Lemma 5, citing its Theorem 3.1; read in arXiv:math/0503442v3, Theorem 3.1(i). The journal version was not read.
