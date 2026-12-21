# Midpoint convergence on a full period for piecewise smooth data

Let $L>0$ and let $h:\mathbb R\to\mathbb R$ have period $2L$ and be piecewise smooth on $[-L,L]$. Put $q_n=n\pi/L$ and take the real Fourier coefficients $a_n,b_n$ of $h$ on this period. For every $t\in\mathbb R$,

$$\lim_{N\to\infty}\left(\frac{a_0}{2}+\sum_{n=1}^N\bigl(a_n\cos(q_n t)+b_n\sin(q_n t)\bigr)\right)=\frac{h(t^-)+h(t^+)}{2}.$$

The one-sided limits are those of the periodic function, also at the ends of the chosen period. At a continuity point the limit is $h(t)$; at a discontinuity it need not equal the assigned value.

## Depends on

- [Piecewise smooth real data on a finite interval](piecewise-smooth-interval-data.md)
- [Real Fourier coefficients on a symmetric period](real-coefficients-on-a-symmetric-period.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): bound changes inside each smooth piece using the bounded derivative there.
- [Function of bounded variation on a set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md): count the two one-sided changes at each subdivision point, including any discrepancy with its assigned value.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../dirichlet-pointwise-convergence.md): after rescaling to period $2\pi$, pair opposite frequencies in the symmetric partial sums.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.12 (11 December 2026), §4.3.1, p. 208 (change of period and coefficients); §4.3.2, p. 211 (piecewise smoothness, Theorem 4.3.1 and the paragraph following it on values assigned at discontinuities).
