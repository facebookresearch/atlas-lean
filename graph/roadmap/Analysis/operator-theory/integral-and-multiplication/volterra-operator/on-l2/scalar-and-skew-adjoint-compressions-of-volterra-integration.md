# Skew-adjoint compressions of Volterra integration

Let $V$ be Volterra integration on $H=L^2((0,1);\mathbb C)$, with ordinary Lebesgue measure. Fix $k\ge1$. Call a complex $k\times k$ matrix $B$ realizable if there is an isometry $W:\mathbb C^k\to H$ such that $W^*VW=B$. This is a **compression**, not a restriction to an invariant subspace.

Suppose $B^*=-B$. List the strictly positive eigenvalues of the Hermitian matrix $-iB$ as $p_1\ge\cdots\ge p_l>0$, and its strictly negative eigenvalues as $-q_1,\ldots,-q_r$ with $q_1\ge\cdots\ge q_r>0$, counting multiplicities. The remaining eigenvalues are zero. Then $B$ is realizable **if and only if**

$$
 p_j\le\frac1{2\pi j}\quad(1\le j\le l),\qquad q_j\le\frac1{2\pi j}\quad(1\le j\le r).
$$

The two lists are tested separately; there is no further restriction on the number of zero entries. Every realizing subspace for a skew-adjoint target lies in the zero-mean hyperplane. Conversely, one can realize every admissible target by trigonometric polynomials there, using at most two Fourier modes per target eigenvector.

In particular, for $k\ge2$ the complete set of complex numbers $z$ for which $zI_k$ is realizable is

$$
 \left\{it:t\in\mathbb R,\ |t|\le\frac{1}{2\pi k}\right\}.
$$

Both endpoints are included. At $k=1$ the criterion above still tests purely imaginary targets, but we make no assertion that the full numerical range lies on the imaginary axis.

## Depends on

- [Singular system of Volterra integration on an interval](singular-system-on-an-interval.md)
- [Compression of an operator to a subspace](../../../eigenvalue-inequalities/cauchy-interlacing-theorem/compression.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fourier series of a square-integrable function converge in L²](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Spectral theorem for compact normal operators](../../../spectral-theory/compact-normal-hilbert-basis.md)

## Expansion

A good expansion links:

- The adjoint of the integration operator on the unit interval.
- The period-one Fourier basis of the zero-mean subspace.
- The finite-dimensional spectral theorem for a Hermitian matrix.
- The dimension bound for the common kernel of finitely many linear functionals.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=59), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.2, (1.23), printed p. 47, for the normalized Fourier basis on an interval of length $2π$; that these exponentials form an orthonormal basis is posed as an exercise in Problem 1.21, printed p. 60. Rescaling gives the period-one Fourier modes used here.

The main result is derived here.
