# Hard Lefschetz and Hodge–Riemann for every ample class of an order filter

Let $M$ be a loopless matroid of rank $r+1$ on a finite nonempty set $E$, and let $P$ be an order filter of its nonempty proper flats. Put $R=A^*(M,P)_{\mathbb R}$ with the degree $\deg_P$ obtained by pullback to the full filter. Take any ample class $\ell\in K_{M,P}$, represented by a strictly convex piecewise linear function on $\Sigma_{M,P}$. For every integer $q\ge 0$ with $2q\le r$:

1. Multiplication by $\ell^{r-2q}$ is an isomorphism from $R^q$ onto $R^{r-q}$.
2. The symmetric form $(a,b)\mapsto(-1)^q\deg_P(a\ell^{r-2q}b)$ on $R^q$ is positive definite on the primitive subspace $\{a\in R^q:\ell^{r-2q+1}a=0\}$.

For the full filter $P=P(M)$ of all nonempty proper flats this concerns every ample class of the ordinary matroid Chow ring, with degree one on the monomial of each maximal flag.

## Expansion

Expand the lexicographic induction on rank and then filter size, starting with the empty filter. For a nonempty filter remove a minimal flat. Separate simplification (Propositions 4.7–4.8 and 6.3, pp. 399, 413), the lower-rank ray stars and the passage to local positivity via Propositions 4.4, 7.7 and 7.13 (pp. 397, 427, 431), including compatibility of degrees. For the one ample class used after hard Lefschetz, separate nonemptiness on the smaller filter (p. 397), ampleness on the contraction star and the two perturbation statements. The contraction has smaller rank; the previous filter has one fewer flat.

## Depends on

- [Bergman fan of an order filter](bergman-fan-of-an-order-filter.md)
- [Chow ring of a matroid with an order filter](chow-ring-of-an-order-filter.md)
- [Ample classes on the Bergman fan of an order filter](ample-cone-of-an-order-filter.md)
- [Degree isomorphism for a matroid with an order filter](top-degree-of-an-order-filter.md)
- [Lefschetz and Hodge–Riemann conditions on a fan](lefschetz-and-positivity-tests-for-fans.md)
- [Bergman fan of a matroid](../bergman-fan.md)
- [Nef and ample classes in the Chow ring of a matroid](../nef-and-ample-classes.md)
- [The Chow ring $A^*(M)_\mathbb{R}$ of a matroid](../chow-ring.md)
- [Graded piece $A^q(M)_\mathbb{R}$ of the Chow ring](../graded-piece.md)
- [Degree map of a matroid of rank $r + 1$](../is-degree-map.md)

## Proof depends on

- [Matroidal flip at a maximal missing flat](matroidal-flip.md): induction on the filter size.
- [The Lefschetz and Hodge–Riemann tests for the empty filter](empty-filter-lefschetz-and-positivity.md)
- [Ray stars of Bergman fans of order filters](ray-stars-of-filtered-bergman-fans.md)
- [Poincaré duality for the Chow ring of an order filter](duality-for-an-order-filter.md)
- [Hard Lefschetz from the local Hodge–Riemann relations](hard-lefschetz-from-local-positivity.md)
- [Hodge–Riemann relations throughout the ample cone](hodge-riemann-throughout-the-ample-cone.md)
- [An ample perturbation across a matroidal flip](ample-perturbation-at-a-flip.md)
- [Hodge–Riemann relations for a perturbed pullback](hodge-riemann-perturbation-at-a-flip.md)

## Sources

- K. Adiprasito, J. Huh and E. Katz, [*Hodge theory for combinatorial geometries*](https://annals.math.princeton.edu/wp-content/uploads/annals-v188-n2-p01-p.pdf), Annals of Mathematics 188 (2018), 381–452, §§2.1 and 3.1, pp. 386, 389–390 (ground set, rank and minors); Definition 3.2, p. 391 and §6.1, pp. 411–412 (full filter); pp. 407–408 (degree); Propositions 4.4, 4.7–4.8 and 6.3, pp. 397, 399 and 413 (ample pullbacks and simplification), Propositions 7.7 and 7.13, pp. 427 and 431 (tensor products and ray quotients); Definitions 7.3–7.4, pp. 424–425 and Definition 7.14, p. 432 (Lefschetz and positivity conventions); §8.2, Theorem 8.8 and proof, pp. 440–441 (both assertions and induction); Theorem 1.4 and the paragraph following it, p. 384 (full fan and strictly submodular case).
- K. Adiprasito, J. Huh and E. Katz, [*Hodge theory for combinatorial geometries*](https://arxiv.org/pdf/1511.02888v2), arXiv:1511.02888v2 (2018), §§2.1 and 3.1, pp. 5 and 8 (ground set and rank), Definitions 7.3–7.4, p. 40 and 7.14, p. 46 (tests), Theorem 8.8 and proof, pp. 54–55 (all filters), Theorem 1.4, p. 4 and the sentence following Theorem 8.8, p. 54 (strictly submodular case). These are the corresponding manuscript locations; the statement follows the published edition above.
