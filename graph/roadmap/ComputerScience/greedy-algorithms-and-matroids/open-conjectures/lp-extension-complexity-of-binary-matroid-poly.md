# Polynomial Extension Complexity of Binary Matroid Polytopes

Does there exist a polynomial $q$ such that the independence polytope of every binary matroid on $n$ elements has a linear extended formulation with at most $q(n)$ inequalities? Graphic and, more generally, regular matroids have such formulations, while some matroids need exponential size.

A matroid $M$ on a finite ground set $E$ with $|E|=n$ is binary if it is the column matroid of a matrix over the two-element field $\mathbb{F}_2$. Its independence polytope is

$$
P(M)=\mathrm{conv}\{\chi^{I}\in\{0,1\}^{E}:\ I\ \text{independent in }M\}.
$$

For a polytope $P\subseteq\mathbb{R}^d$, its extension complexity $\mathrm{xc}(P)$ is the least number of facets of a polyhedron $Q\subseteq\mathbb{R}^{d'}$ that maps onto $P$ under a linear projection. The question: is there a polynomial $q$ such that

$$
\mathrm{xc}(P(M))\le q(|E|)\qquad\text{for every binary matroid }M?
$$

Its negation is existential: for every polynomial $q$ some binary matroid $M$ has $\mathrm{xc}(P(M))>q(|E|)$, so there is a sequence of binary matroids $M_1,M_2,\dots$ with ground sets of sizes $n_j\to\infty$ and $\mathrm{xc}(P(M_j))\ge n_j^{\omega(1)}$. A stronger explicit form asks for such a sequence that is constructed by a deterministic algorithm, for instance one outputting an $\mathbb{F}_2$-representation of $M_j$ in time polynomial in $n_j$; Rothvoß's counting argument gives neither form for binary matroids. Graphic, cographic and regular matroids are binary, so the question asks whether the known polynomial bounds extend from regular to all binary matroids.

## What would settle it

A construction of extended formulations of polynomial size for the independence polytopes of all binary matroids would answer the question positively. A proof that some sequence of binary matroids has superpolynomial extension complexity, for example by counting or by a nonconstructive argument, would answer it negatively in the existential form. An explicitly constructed such sequence would also answer the stronger explicit form, which counting arguments do not provide.

## Status

As of 2026-12-12, Aprile and Fiorini suggest, in the version cited, that general binary matroids may have superpolynomial extension complexity and describe how a generalization of their circuit-dominant formulation would give explicit such matroids, and the polynomial bound for binary matroids is posed as a conjecture in the matroid community; this page does not certify its present status. For a graphic matroid, Wong and Martin give extended formulations of size $O(n^3)$ for the [spanning tree polytope](../../approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/spanning-tree-polytope.md), giving polynomial bounds for [graphic matroids](../graphic-matroid/graphic-matroid.md) and cographic matroids. Aprile and Fiorini prove $\mathrm{xc}(P(M))=O(n^6)$ for every regular matroid. Rothvoß proves by counting that there are matroids on $n$ elements whose independence polytopes have extension complexity $2^{n/2\cdot(1-o(1))}$, without giving an explicit family; optimizing over a polytope given by the rank inequalities of [Edmonds' theorem](../../../Combinatorics/matroid-theory/matroid-polytopes-and-polymatroids/edmonds-matroid-polytope-theorem.md) is easy with an independence oracle, so these lower bounds concern formulation size only.

## Depends on

- [Extended formulations and extension complexity](../../approximation-algorithms/extended-formulations-and-extension-complexity/extended-formulation.md)
- [Edmonds' matroid polytope theorem](../../../Combinatorics/matroid-theory/matroid-polytopes-and-polymatroids/edmonds-matroid-polytope-theorem.md)

## Proof depends on

None.

## Sources

- M. Aprile and S. Fiorini, "Regular matroids have polynomial extension complexity", Mathematics of Operations Research 47(1) (2022) 540–559, [https://doi.org/10.1287/moor.2021.1137](https://doi.org/10.1287/moor.2021.1137); arXiv:1909.08539v2, [https://arxiv.org/abs/1909.08539v2](https://arxiv.org/abs/1909.08539v2), remarks after the circuit-dominant formulation.
- T. Rothvoß, "Some 0/1 polytopes need exponential size extended formulations", Mathematical Programming 142 (2013); arXiv:1105.0036v1, [https://arxiv.org/abs/1105.0036v1](https://arxiv.org/abs/1105.0036v1), abstract.
- R. K. Martin, "Using separation algorithms to generate mixed integer model reformulations", Operations Research Letters 10 (1991).
- The Matroid Union (blog), "Extended formulations of matroid polytopes", conjecture list (cited beside the refereed sources above), [http://matroidunion.org/?p=1603](http://matroidunion.org/?p=1603).
