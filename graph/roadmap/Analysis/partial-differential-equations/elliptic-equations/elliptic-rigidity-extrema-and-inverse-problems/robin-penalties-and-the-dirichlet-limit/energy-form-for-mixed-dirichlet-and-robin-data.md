# Energy form for mixed Dirichlet and Robin data

Let $\Omega\subset\mathbb R^d$ be a bounded smooth domain. Take a surface-measurable Dirichlet part $D\subseteq\partial\Omega$ with relative boundary of surface measure zero and set $R=\partial\Omega\setminus D$. Write $Tu$ for the Sobolev trace, which agrees with restriction for smooth fields. For a constant real Robin parameter $\alpha$, use the form domain and quadratic form

$$V_D=\{u\in H^1(\Omega):Tu=0\text{ on }D\},\qquad Q_{\alpha,D}(u)=\int_\Omega |\nabla u|^2\,dx+\alpha\int_R|Tu|^2\,dS.$$

The trace condition is understood up to surface measure zero. The mass for the eigenvalue problem is $\|u\|_2^2=\int_\Omega|u|^2\,dx$. For $D=\partial\Omega$ the surface term is absent.

## Depends on

- [Sobolev trace theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): defines the endpoint-free trace on the boundary portions.
- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Domain with `Cᵏ` boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Related topics


## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=369), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, (13.1.1)–(13.1.5), p. 359, and the finite-energy space used in the proof of Theorem 13.1.4, p. 361.
