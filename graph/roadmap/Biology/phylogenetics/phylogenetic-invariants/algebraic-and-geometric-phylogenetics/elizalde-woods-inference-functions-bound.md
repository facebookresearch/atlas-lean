# Elizalde-Woods bound on the number of inference functions of a graphical model

For a graphical model with a fixed number of parameters, only polynomially many of the exponentially many maps from observations to explanations arise as maximum a posteriori inference functions, as parameters vary.

Consider a graphical model with $d$ parameters on a graph with $E$ edges in which each hidden explanation $h$ of an observation $\sigma$ contributes the monomial $\prod_i\theta_i^{a_i(h,\sigma)}$ with each edge contributing one parameter factor, so that $\sum_ia_i(h,\sigma)=E$. Fix a total order on explanations. For a parameter value $\theta$, the inference function $\sigma\mapsto h^\ast_\theta(\sigma)$ assigns to each observation the first explanation, in this order, among those of maximal probability (the consistent tie-break of Definition 8 of Elizalde–Woods).

**Theorem (Elizalde–Woods, 2007).** Under the hypotheses above (Theorem 1 of Elizalde–Woods; the result is also presented in Elizalde's chapter on inference functions in the cited volume), for fixed $d$ the number of distinct maps $h^\ast_\theta$, as $\theta$ ranges over all parameter values, is bounded by a polynomial in $E$ of degree $d(d-1)$:

$$
\#\{\text{inference functions}\}=O\big(E^{\,d(d-1)}\big)\qquad(d\ \text{fixed}).
$$

Each inference function corresponds to a region of the common refinement of the normal fans of the polytopes $\mathrm{NP}(f_\sigma)$. Every wall of these fans is orthogonal to an edge direction $a-a'$ with $a,a'\in\{0,\dots,E\}^d$, so all walls lie in at most $(2E+1)^d$ hyperplanes through the origin, and an arrangement of $N$ central hyperplanes in $\mathbb R^d$ has $O(N^{d-1})$ regions; this gives $O(E^{d(d-1)})$ independently of the number of observations. For hidden Markov models of length $E$ the bound is polynomial, whereas the number of all maps from observations to explanations grows doubly exponentially.

## Depends on

None.

## Proof depends on

- [Newton polytope of a Laurent polynomial](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/newton-polytope.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Inference functions as normal-fan regions of the likelihood Newton polytope.
2. Bounding vertices of Minkowski-sum polytopes of fixed dimension.
3. Polynomial bound for HMMs and sequence alignment models.

## Sources

- [S. Elizalde, *Inference functions*, in L. Pachter and B. Sturmfels (eds.), Algebraic Statistics for Computational Biology, Cambridge University Press (2005)](https://doi.org/10.1017/cbo9780511610684.013)
- S. Elizalde and K. Woods, *Bounds on the number of inference functions of a graphical model*, Statistica Sinica 17 (2007), 1395-1415.
