# Constructible sheaf on a poset-stratified space

Let $s\colon X\to P$ be a poset-stratified topological space and $\mathcal E$ a presentable $\infty$-category. An ordinary sheaf $F\in\operatorname{Sh}(X;\mathcal E)$ is *$P$-constructible* if, for every $p\in P$, its inverse image $i_p^*F$ along $i_p\colon X_p=s^{-1}(p)\hookrightarrow X$ is a locally constant ordinary sheaf on the subspace $X_p$. Write $\operatorname{Cons}_P(X;\mathcal E)$ for the full subcategory of $\operatorname{Sh}(X;\mathcal E)$ on these objects.

Here $i_p^*$ is sheaf inverse image, the left adjoint to direct image; it is not merely evaluation on opens of $X$ contained in a stratum. Neither the definition nor the stratum test imposes a finiteness condition on the coefficient objects, conicality, or the ascending chain condition on $P$.

## Depends on

- [Poset-stratified topological space](../poset-stratified-space.md)
- [Locally constant sheaf on a topological space](locally-constant-open-sheaf.md)

## Sources

- Peter J. Haine, Mauro Porta and Jean-Baptiste Teyssier, [*The homotopy-invariance of constructible sheaves*](https://doi.org/10.4310/hha.2023.v25.n2.a6), 2023, Definition 5.2.1 for arbitrary $P$ and presentable coefficients. Definition 5.2.2 is the separate hyperconstructible condition.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition A.5.2, in the space-valued case used in Appendix A.
