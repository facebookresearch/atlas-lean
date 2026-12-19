# Testing restriction to a transverse zero set by wedging with the normal differentials

Let $X$ be a complex manifold of dimension $d$ and $1\le k\le d$. Let $Q_1,\ldots,Q_k:X\to\mathbb C$ be holomorphic with complex-linearly independent differentials at each point. Put $S=\{Q_1=\cdots=Q_k=0\}$ and let $\iota:S\hookrightarrow X$ be the inclusion. For any holomorphic $(d-k)$-form $\eta$ on $X$,

$$
\iota^*\eta=0
\quad\Longleftrightarrow\quad
(dQ_1\wedge\cdots\wedge dQ_k\wedge\eta)_z=0
\quad\text{for every }z\in S.
$$

On the left, $\eta_z$ is tested on vectors in the common kernel $T_zS=\bigcap_{j=1}^k\ker dQ_j(z)$. On the right, the top form is tested on the full ambient space $T_zX$ at points of $S$, not pulled back to $S$. For $k=d$, a zero-form is a function.

## Depends on

- [Holomorphic forms](../../../../../AlgebraicGeometry/not-yet-classified/holomorphic-de-rham/holomorphic-forms.md)
- [Ordered wedge of linear forms](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-prod.md)
- [Wedge of two alternating forms](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-fin.md)

## Proof depends on

- [Inverse function theorem on manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md), in complex analytic coordinates
- In a coordinate chart the increasing wedges of the coordinate differentials form a basis for forms of each degree.
- Pullback by an inclusion evaluates a form on tangent vectors to the submanifold.
- [Wedge products of linear forms are determinants](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-prod-apply.md)
- [Graded commutativity of the wedge product](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-fin-comm.md)

## Sources

- R. Pemantle, M. C. Wilson and S. Melczer, [*Analytic Combinatorics in Several Variables*](https://doi.org/10.1017/9781108874144), expanded second edition, Cambridge University Press (2024). Locations in the [authors’ PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=480): Appendix A, Exercises A.17–A.18 and their coordinate hints, p. 480; the exterior basis and pullback convention, pp. 469–471; holomorphic forms, p. 477. The proof of Theorem C.17(i), p. 512, uses this test.
