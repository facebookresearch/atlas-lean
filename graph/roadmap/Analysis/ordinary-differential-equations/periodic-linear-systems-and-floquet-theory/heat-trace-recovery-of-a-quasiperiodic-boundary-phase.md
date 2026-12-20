# Short-time heat traces determine the cell length and the boundary phase up to conjugation

On complex $L^2(0,L)$, $L>0$, let $\theta$ be real and let $H_\theta=-d^2/dx^2$ on the $H^2$ domain with $u(L)=e^{i\theta}u(0)$ and $u'(L)=e^{i\theta}u'(0)$. This operator is self-adjoint and nonnegative. Put $Z(t)=\operatorname{tr}(e^{-tH_\theta})$, where the heat semigroup $e^{-tH_\theta}$ is defined by the functional calculus of $H_\theta$, with no factor in front of $t$. Exact samples at **any** positive times $t_j\to0$ determine $L$ and $e^{i\theta}$ up to complex conjugation:

$$
 L=\lim_j\sqrt{4\pi t_j}\,Z(t_j),\qquad
 \cos\theta=\lim_j\frac12\exp\!\left(\frac{L^2}{4t_j}\right)
 \left(\frac{\sqrt{4\pi t_j}}{L}Z(t_j)-1\right).
$$

In the second formula $L$ is the exact length obtained from the first limit. The phase information is exponentially small before rescaling. More precisely, if $a=L^2/(4t)$, then for every $t>0$

$$
 \left|\frac{e^a}{2}\left(\frac{\sqrt{4\pi t}}{L}Z(t)-1\right)-\cos\theta\right|
 \le\frac{e^{-3a}}{1-e^{-5a}}.
$$

This bound is independent of the phase and also applies when $\cos\theta=0$. Conversely, a phase and its conjugate give exactly the same heat trace at every positive time; one cannot in general distinguish them from these data.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)

## Proof depends on

- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier coefficients determine a continuous function](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-of-fourier-coeff-eq.md)

## Expansion

A good expansion links:

- a page stating that $H_\theta$ is self-adjoint, with orthonormal eigenbasis $L^{-1/2}e^{ik_nx}$ and eigenvalues $k_n^2$, where $k_n=(2\pi n+\theta)/L$, $n\in\mathbb Z$;
- a page stating that the functional calculus of a self-adjoint operator with an orthonormal eigenbasis acts on each eigenvector by the value at its eigenvalue;
- a page stating that a positive operator with summable diagonal in an orthonormal basis is trace class, with that sum as its trace;
- a page on the Fourier expansion in $\theta$ of the periodized Gaussian $\sum_ne^{-s(2\pi n+\theta)^2}$, $s>0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=105), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.6, example (2.112)–(2.113), printed p. 93, for the endpoint phase in the first-derivative domain on an interval of length $2\pi$ (distinct from the defect parameter). The main result is derived here.
