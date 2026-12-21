# Counting eigenvalues in an open energy interval by a mixed Wronskian

Let $L$ be a regular Sturm–Liouville operator with real coefficients, positive leading coefficient and weight on a finite interval, and separated real boundary conditions. Take $\lambda_0<\lambda_1$. Let $u_a(\lambda)$ and $u_b(\lambda)$ be nonzero real solutions at energy $\lambda$ satisfying the left and right boundary conditions, respectively. The number of eigenvalues in the **open** interval $(\lambda_0,\lambda_1)$ is

$$\mathcal F\big(u_a(\lambda_0),u_b(\lambda_1)\big)=\mathcal F\big(u_b(\lambda_0),u_a(\lambda_1)\big).$$

An eigenvalue equal to either endpoint is not counted. The pairs use opposite endpoint solutions and different energies, not two independent solutions at one energy.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](../../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md)
- [Prüfer coordinates of a nonzero solution](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
- [Weighted number of Wronskian sign flips from endpoint phases](signed-count-from-endpoint-phase-differences.md)
- [Mixed Wronskian of two regular Sturm–Liouville solutions](mixed-wronskian-of-two-weighted-equations.md)
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Relative oscillation counts the difference of two spectral counts](relative-oscillation-for-two-regular-operators.md): take both operators to be $L$. Subtracting the count through $\lambda_0$ from the count strictly below $\lambda_1$ leaves precisely the eigenvalues strictly between the cutoffs.
- [Weighted number of Wronskian sign flips from endpoint phases](signed-count-from-endpoint-phase-differences.md): nonzero rescalings of an endpoint solution change its lifted angle by a constant integer multiple of $\pi$, shifting both rounded quantities by the same integer.

## Related topics

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../dirichlet-eigenvalues-eq-nat-sq.md): the Dirichlet spectrum of the free equation on (0,π) is an explicit test of which endpoints are excluded; the relative count does not assume Dirichlet data.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=182), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.5, Corollary 5.23, p. 172, (5.101) and the observation on the sign of crossings immediately before Theorem 5.22.
