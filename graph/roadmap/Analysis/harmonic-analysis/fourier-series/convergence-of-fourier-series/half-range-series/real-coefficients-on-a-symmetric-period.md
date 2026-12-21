# Real Fourier coefficients on a symmetric period

Let $L>0$ and let $h:\mathbb R\to\mathbb R$ have period $2L$ and be integrable on $[-L,L]$. Put $q_n=n\pi/L$. The real cosine and sine coefficients for this period are

$$a_n=\frac1L\int_{-L}^{L}h(t)\cos(q_n t)\,dt\quad(n\ge0),\qquad b_n=\frac1L\int_{-L}^{L}h(t)\sin(q_n t)\,dt\quad(n\ge1).$$

The corresponding Fourier series is

$$\frac{a_0}{2}+\sum_{n=1}^\infty \bigl(a_n\cos(q_n t)+b_n\sin(q_n t)\bigr).$$

The constant term is $a_0/2$, the mean over a full period. Writing the series in this form does not assume it converges to $h$.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the coefficient integrals use ordinary length measure.
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): the finite sums are truncated at a common frequency index $n=N$.

## Related topics

- [Fourier coefficients of the lifted periodic function](../../absolutely-convergent-fourier-series/fourier-coeff-lift-periodic-continuous-m.md): the complex exponential convention on a period of length $T$ uses the normalization $1/T$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §4.3.1, p. 208, coefficient integrals after the substitution $s=\pi t/L$; §4.2.3, pp. 200–201, for the real trigonometric series on the $2\pi$ period.
