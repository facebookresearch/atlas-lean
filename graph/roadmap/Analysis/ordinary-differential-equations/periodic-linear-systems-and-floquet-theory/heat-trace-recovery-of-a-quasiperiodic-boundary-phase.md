# Short-time heat traces determine the cell length and the boundary phase up to conjugation

On complex $L^2(0,L)$, $L>0$, let $H_\theta=-d^2/dx^2$ on the $H^2$ domain with $u(L)=e^{i\theta}u(0)$ and $u'(L)=e^{i\theta}u'(0)$. Put $Z(t)=\operatorname{tr}(e^{-tH_\theta})$, with the time scale fixed as written. Exact samples at **any** positive times $t_j\to0$ determine $L$ and $e^{i\theta}$ up to complex conjugation:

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

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): the multiplier is the scalar acquired by both components $(u,u')$ of the Cauchy data after one cell.
- [The trace-class ideal and its basis-independent cyclic trace](../../operator-theory/spectral-theory/trace-class-ideal-and-cyclic-trace.md): for a positive operator diagonal in an orthonormal basis, summability of its diagonal gives a finite trace equal to the sum of those entries.

## Proof depends on

- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md): put $k_n=(2\pi n+\theta)/L$ for $n\in\mathbb Z$. The functions $e_n(x)=L^{-1/2}e^{ik_nx}$ are orthonormal. If a function is perpendicular to all of them, multiplication by $e^{-i\theta x/L}$ reduces the assertion to vanishing of all ordinary Fourier coefficients on one cell, hence the function is zero. Each $e_n$ satisfies both boundary conditions and has eigenvalue $k_n^2$. Integration by parts twice on the stated domain has canceling boundary terms, so the coefficients of $H_\theta u$ are $k_n^2\langle e_n,u\rangle$. Conversely, if those coefficients are square summable for an $L^2$ input, its partial sums converge in $H^2$ by orthogonality of the modes and the derivative multipliers $ik_n,-k_n^2$. The endpoint conditions pass to the limit (the value and first-derivative series converge uniformly by Cauchy–Schwarz with the weight $1+k_n^4$). This real diagonal realization is self-adjoint. Its heat eigenvalues are $e^{-tk_n^2}$, which are summable for $t>0$.
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md): for fixed $t>0$ regard $Z$ as a continuous $2\pi$-periodic function of the phase: the sum $\sum_n e^{-t(2\pi n+\theta)^2/L^2}$ converges uniformly on $0\le\theta\le2\pi$ by Gaussian tail bounds. Its Fourier coefficient at integer $m$ is $(2\pi)^{-1}\int_{\mathbb R}e^{-t y^2/L^2}e^{-imy}\,dy$, by integrating termwise and translating over successive cells ($e^{2\pi i mn}=1$). The Gaussian transform with cycles-per-unit frequency $m/(2\pi)$ gives $L e^{-m^2a}/\sqrt{4\pi t}$.
- [Fourier coefficients determine a continuous function](../../harmonic-analysis/fourier-series/uniqueness-of-fourier-coefficients/eq-of-fourier-coeff-eq.md): these coefficients are absolutely summable. The resulting continuous Fourier series has the same coefficients as the trace, so they agree. Pairing opposite integers gives $\sqrt{4\pi t}\,Z(t)/L=1+2\sum_{m\ge1}e^{-m^2a}\cos(m\theta)$. The tail after the constant tends uniformly to zero as $a\to\infty$, since $\sum_{m\ge1}e^{-m^2a}\le e^{-a}/(1-e^{-a})$. This yields the length. Subtracting the constant and multiplying by $e^a/2$ isolates $\cos\theta$: for $m=2+j$, $j\ge0$, we have $m^2-1\ge3+5j$. Summing the geometric majorant proves the stated bound and the second limit. A unit complex number with given real part is determined up to conjugation, and every cosine in the series is unchanged by $\theta\mapsto-\theta$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=105), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.6, example (2.112)–(2.113), printed p. 93, for the endpoint phase in the first-derivative domain on an interval of length $2\pi$ (distinct from the defect parameter); §7.1, Lemma 7.3, (7.8), printed pp. 188–189, for the Fourier transform of a Gaussian. The heat trace on a cell of arbitrary length, the two inverse limits and the uniform tail estimate are deductions here, not results asserted in those passages.
