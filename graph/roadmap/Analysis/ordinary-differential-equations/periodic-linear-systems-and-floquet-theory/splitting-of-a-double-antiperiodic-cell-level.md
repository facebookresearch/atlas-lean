# Splitting of the lowest antiperiodic level in a weak periodic potential

Let $V$ be a real continuous $2\pi$-periodic potential. On $L^2(0,2\pi;\mathbb C)$ consider the Hill operator $H_\varepsilon=-d^2/dx^2+\varepsilon V$, $\varepsilon\in\mathbb R$, on the $H^2$ domain with $u(2\pi)=-u(0)$ and $u'(2\pi)=-u'(0)$. Order its eigenvalues $\lambda_1\le\lambda_2\le\lambda_3\le\cdots$ with multiplicity. Write

$$
 v_j=\frac{1}{2\pi}\int_0^{2\pi} V(x)e^{-ijx}\,dx,\qquad \delta=|\varepsilon|\|V\|_\infty.
$$

For $\delta\le1/4$, put $\theta_1=1/4+\varepsilon v_0-|\varepsilon v_1|$ and $\theta_2=1/4+\varepsilon v_0+|\varepsilon v_1|$. Then

$$
 \theta_j-\delta^2\le\lambda_j\le\theta_j\quad (j=1,2),\qquad \lambda_3\ge9/4-\delta.
$$

In particular the spacing of these two cell levels differs from $2|\varepsilon v_1|$ by at most $\delta^2$. If $v_1=0$, there is no first-order splitting. This statement measures a spacing at a fixed antiperiodic multiplier; it does not identify a gap in the spectrum on the whole line.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): the antiperiodic cell conditions mean that both components of the Cauchy data acquire the Floquet multiplier $-1$ after one period.

## Proof depends on

- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md): the functions $e_k(x)=e^{i(k+1/2)x}/\sqrt{2\pi}$, $k\in\mathbb Z$, are orthonormal by integration. Multiplying by $e^{-ix/2}$ turns them into the ordinary complete Fourier system, so they are complete too. Each meets both antiperiodic conditions and has free eigenvalue $(k+1/2)^2$. In these coordinates the free domain consists of sequences with $\sum_k(1+|k+1/2|^4)|u_k|^2<\infty$: integration by parts twice has no boundary terms, and conversely the Fourier sums of such a sequence converge in $H^2$ with the two trace conditions preserved. Thus the free operator is self-adjoint and the first double level $1/4$ is separated from the rest by $2$.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): $H_\varepsilon$ is self-adjoint on the same domain: adding a bounded self-adjoint operator leaves the adjoint domain unchanged and adds that operator to the adjoint. The diagonal inverse $(H_0+I)^{-1}$ is compact by finite truncation. Since $\|\varepsilon V(H_0+I)^{-1}\|\le\delta/(1+1/4)<1$, the factorization of $H_\varepsilon+I$ and the Neumann series give a compact inverse there as well. This inverse is positive, self-adjoint and injective, so its compact spectral basis gives an eigenbasis for $H_\varepsilon$ with levels tending to infinity. The $j$th level equals the infimum over $j$-dimensional domain subspaces of their supremal unit Rayleigh quotient: the first $j$ eigenvectors give equality, and each such subspace contains a unit vector perpendicular to the first $j-1$. This argument also applies to $H_0$.
- [Rayleigh form of an operator](../../operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/rayleigh-form.md): let $P$ project onto the two modes $e_0,e_{-1}$. On that plane the compressed matrix has equal diagonal entries $1/4+\varepsilon v_0$ and conjugate off-diagonal entries $\varepsilon v_1,\varepsilon\overline{v_1}$; its eigenvalues are $\theta_1,\theta_2$. Testing their first $j$ eigenvectors gives $\lambda_j\le\theta_j$. For a domain vector $u=p+q$ with $p=Pu$, the mixed term is at least $-2\delta\|p\|\|q\|\ge-\delta^2\|p\|^2-\|q\|^2$. Thus its quadratic form is bounded below by that of the compressed matrix minus $\delta^2 I$ on the plane, plus $(9/4-\delta-1)I$ on its complement. The latter coefficient is at least $1$, while $\theta_2\le1/4+\delta\le1/2$ by the compression norm bound. In each $j$-dimensional trial subspace, $j=1,2$, take a unit vector perpendicular to the first $j-1$ compressed eigenvectors: its lower bound is at least $\theta_j-\delta^2$. Finally $H_\varepsilon\ge H_0-\delta I$ gives the third-level estimate. Both errors $\theta_j-\lambda_j$ lie in the same interval $[0,\delta^2]$, giving the spacing bound.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=398), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Example 13.4.8, printed p. 385, and “Band spectrum”, printed p. 388, for the periodic Schrödinger model and its quasiperiodic cell spectra.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=153), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.4, Theorem 4.14, printed p. 141, for the variational eigenvalue principle. Proving that theorem is posed as an exercise in Problem 4.11, printed p. 141. The discrete-spectrum variational argument is given above; the first-harmonic splitting and its explicit quadratic error are deductions for this cell, not claims of either source.
