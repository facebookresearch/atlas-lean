# Gaussian covariance spectra from sparse norm cumulants

Let $X$ be Gaussian in a separable real Hilbert space, with mean $m$ and positive semidefinite trace-class covariance $C$. For $Y=\|X\|^2$, suppose the exact cumulants $\kappa_k(Y)$ are known at a labeled **unbounded** subset $I\subset\{2,3,\ldots\}$. The orders need not be consecutive or regularly spaced. These data determine every distinct positive eigenvalue $\lambda$ of $C$, its multiplicity $d_\lambda$, and the squared length $a_\lambda=\|P_\lambda m\|^2$ of the mean projected onto its eigenspace. Conversely these quantities determine all cumulants of order at least two.

## Depends on

- [Finiteness of large eigenvalues of a compact self-adjoint operator](finite-eigenvalues-of-ge.md): the positive eigenvalues of $C$ form a finite or decreasing sequence, which indexes the recovered levels.
- [Trace-class operators](../trace-class-and-traces/trace-class-operators.md): the covariance $C$ is trace class.

## Proof depends on

- [Moment-ratio gamma approximation to Gaussian quadratic form tails](../../../../Biology/statistical-genetics/association-tests/skat-variance-component-test/moment-matching-p-values-for-gaussian-quadratic-forms/moment-ratio-gamma-approximation-to-gaussian-quadratic-form-tails.md): the forward cumulant formula for a Gaussian quadratic form in finitely many coordinates.
- [Karhunen–Loève expansion of a Gaussian random series](../../../../Probability/bayesian-statistics/karhunen-loeve-expansion-of-a-gaussian-random-series.md): the expansion of $X$ in independent Gaussian coordinates along an eigenbasis of $C$.
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](spectral-theorem-range-decomposition.md): the orthonormal basis of the whole space made of eigenvectors of $C$ and a basis of $\ker C$.

## Expansion

A good expansion links:

- Gaussian random elements of a separable real Hilbert space, their mean and covariance operator.
- Cumulants of a real random variable whose moment-generating function exists near zero, defined as the derivatives at zero of the logarithm of that function.
- The cumulants of $\|X\|^2$: $\kappa_k=2^{k-1}(k-1)!\sum_{\lambda>0}(d_\lambda\lambda^k+k\,a_\lambda\lambda^{k-1})$ for $k\ge2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorem 6.6, (6.6), printed p. 160, for the compact self-adjoint spectral decomposition; Lemma 6.15, (6.28), printed pp. 167–168, for the trace and its computation in an eigenbasis.

The main result is derived here.
