# Hermitian spectra from fixed-rank variance frontiers

Let $A$ be a Hermitian matrix with simple eigenvalues $a_1<\cdots<a_d$. Fix a known integer $1\le r<d$ and let $P$ range over all rank-$r$ orthogonal projections. In the state $P/r$ the mean and variance are

$$ x=\operatorname{tr}(PA)/r,\qquad v=\operatorname{tr}(PA^2)/r-x^2.$$

The observations are the smallest and largest possible $v$ at each attainable, **labeled** $x$, including the endpoints of the mean interval. The dimension $d$ is not given. The variance is that of the mixed state, not the average of the variances of vectors in a chosen ensemble.

These two frontier functions together determine $d$ and the spectrum $a_1<\cdots<a_d$, hence the unitary equivalence class of $A$.

## Depends on

- [Basis trace equals trace](../../../operator-theory/spectral-theory/trace-class-and-traces/basis-trace-eq-trace.md): the trace in the definitions of $x$ and $v$, as the diagonal sum in any orthonormal basis.

## Proof depends on

- [Schur's theorem on diagonals of self-adjoint operators](../../../operator-theory/eigenvalue-inequalities/schur-diagonal-eigenvalues-doubly-stocha.md): the diagonal of $P$ in an eigenbasis of $A$, which places every moment pair in the convex hull of the points $r^{-1}\sum_{j\in I}(a_j,a_j^2)$ over $r$-subsets $I$.

## Expansion

- The capped simplex $\{p\in[0,1]^d:\sum_ip_i=r\}$ is the convex hull of the indicator vectors of $r$-subsets.
- The minimum of a linear function over the convex hull of a finite set is attained at a point of that set.
- The lower and upper boundaries of the convex hull of the points $r^{-1}\sum_{j\in I}(a_j,a_j^2)$: consecutive blocks of $r$ levels, and complements of consecutive blocks of $d-r$ levels.
- Two Hermitian matrices with the same eigenvalues are unitarily equivalent (spectral theorem).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for vector expectation and variance, and Lemma 6.15, (6.28), printed pp. 167–168, for the trace convention. The equality of rank and trace for an orthogonal projection is posed as an exercise in Problem 6.10, printed p. 169; only its finite-dimensional case is used here.

The main result is derived here.
