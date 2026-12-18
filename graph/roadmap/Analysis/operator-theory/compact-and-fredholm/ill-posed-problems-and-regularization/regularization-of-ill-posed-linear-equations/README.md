# Regularization of ill-posed linear equations

A linear equation $Ax = y$ with a compact operator $A$ between Hilbert spaces, whose range is infinite-dimensional, is ill-posed: the singular values of $A$ accumulate at $0$, solvability is the Picard condition that the data lie in the closure of the range and satisfy the required decay of their singular coefficients, and the minimal-norm solution depends discontinuously on $y$. Regularization replaces the unbounded inverse by a family of bounded operators together with a rule that ties the regularization parameter to the noise level, such as Tikhonov regularization, truncated singular value expansion, or an iteration stopped by the discrepancy principle.

- [Singular value expansion of a compact operator](singular-value-expansion-of-a-compact-operator.md)
- [Picard criterion](picard-criterion.md)
- [Residual monotonicity and convergence of Landweber iteration](landweber-residual-monotonicity-and-convergence.md)
- [Error monotonicity inequality for Landweber iteration before discrepancy stopping](landweber-error-monotonicity.md)
- [Landweber iteration stopped by the discrepancy principle](landweber-iteration-with-the-discrepancy-principle.md)

## Related topics

- [Tikhonov regularization](../../../../convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/README.md): the variational regularization $\min \|Ax - y\|^2 + \alpha \|x\|^2$ and its normal equations.
- [Spectral theorem for compact self-adjoint operators](../../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/README.md): the eigenvalue expansion of $A^* A$ behind the singular value expansion.
- [Bayesian inverse problems](../../../../../Probability/bayesian-statistics/bayesian-inverse-problems/README.md): the probabilistic treatment of the same equations, with a prior in place of a penalty.
- [Null space in travel-time tomography](../../../../../EarthScience/geophysical-data-and-inversion/null-space-in-travel-time-tomography/README.md): non-uniqueness of a discretized inverse problem from its null space.

## Sources

- B. Jin, *Computational Inverse Problems* (Topics in Numerical Analysis II), lecture slides, Chinese University of Hong Kong, autumn 2024: Lecture 2, <https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect2.pdf>, and Lecture 6, <https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect6.pdf>.
- M. Benning and M. Burger, Modern regularization methods for inverse problems, *Acta Numerica* 27 (2018), 1–111, preprint <https://arxiv.org/abs/1801.09922>: §4.1 (Abstract linear regularization methods), Definitions 4.1–4.3.
