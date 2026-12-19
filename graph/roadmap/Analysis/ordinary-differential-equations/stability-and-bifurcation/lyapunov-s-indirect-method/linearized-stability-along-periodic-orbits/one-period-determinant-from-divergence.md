# One-period determinant from divergence along the orbit

Let $\gamma(t)=\Phi_t(x_0)$ be a nonconstant periodic solution of a $C^1$ autonomous vector field $f$ on an open subset of $\mathbb R^n$, of least positive period $T$. For the state derivative after one period,

$$
\det D\Phi_T(x_0)=\exp\!\left(\int_0^T \operatorname{div}f(\gamma(t))\,dt\right),\qquad
\operatorname{div}f(z)=\sum_{j=1}^{n}\partial_j f_j(z).
$$

## Depends on

- [Divergence of a vector field](../../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [First variational equation along a periodic solution](first-variation-along-a-periodic-solution.md)
- [Jacobian matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Determinant of a linear map](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [The derivative solves the variational equation](../../../dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)
- [Differentiability in the initial point](../../../dependence-on-initial-data/has-fderiv-at-solutions-initial.md)
- [Liouville's formula for the principal matrix solution](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=329), AMS Graduate Studies in Mathematics 140, §12.1, p. 316, (12.3)–(12.5) with initial time zero; §12.2, p. 318, (12.11) using §3.4, p. 83, (3.91).
