# Real vector bundles over a space with involution

Let $X$ be a compact Hausdorff space with a continuous involution
$\tau:X\to X$. A Real vector bundle is a finite complex vector bundle $p:E\to X$,
whose rank may vary locally, with a continuous involution $J:E\to E$ satisfying
$p\circ J=\tau\circ p$ and whose map $E_x\to E_{\tau(x)}$ is conjugate-linear.
Morphisms over $X$ are continuous complex-linear bundle maps commuting with the
involutions.

## Construction

The total-space and base involutions are part of the bundle data; their squares are identities.

## Depends on

- [Topological spaces](../../../../Topology/topological-spaces/topological-space.md)
- [Compact spaces](../../../../Topology/topological-spaces/compact-space.md)
- [Continuous maps](../../../../Topology/topological-spaces/continuous-map.md)
- [Modules and vector spaces](../../../../Algebra/modules/module.md)

## Expansion

Supply the finite complex vector-bundle constructor with locally
varying ranks, its local trivializations, and the compatible continuous base and
total-space involutions. Fixed-model vector bundles give the construction on
individual rank strata; a general Real bundle requires the locally varying
construction and its conjugate-linear transition compatibility.

## Sources

- M. F. Atiyah, K-theory and reality, Quarterly Journal of Mathematics 17 (1966), 367–386, DOI 10.1093/qmath/17.1.367 — [checked edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/atiyahkr.pdf), §1, printed pp. 368–370.
