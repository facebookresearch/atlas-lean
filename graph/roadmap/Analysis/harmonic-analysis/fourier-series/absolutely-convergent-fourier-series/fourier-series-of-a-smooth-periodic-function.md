# The Fourier series of a smooth periodic function converges with all derivatives

Let $L>0$ and let $f\colon\mathbb R\to\mathbb C$ be smooth and $L$-periodic, with the Fourier coefficients $c_n=\frac1L\int_0^Lf(x)e^{-2\pi inx/L}\,dx$ for $n\in\mathbb Z$.

1. For every $j\ge0$ the $n$-th Fourier coefficient of $f^{(j)}$ is $(2\pi in/L)^jc_n$. So $|c_n|\le\bigl(\tfrac L{2\pi|n|}\bigr)^j\sup_x|f^{(j)}(x)|$ for $n\ne0$.
2. For every $j\ge0$ the $j$-th derivatives of the partial sums $\sum_{|n|\le N}c_ne^{2\pi inx/L}$ converge to $f^{(j)}$ uniformly on $\mathbb R$ as $N\to\infty$.

## Depends on

None.

## Proof depends on

- [Coefficient identity for a $C^1$ periodic function](fourier-coeff-on-eq-of-has-deriv-at.md), for item 1
- [Uniform convergence of the Fourier series of a $C^1$ periodic function](has-sum-fourier-series-of-has-deriv-at.md), for item 2

## Expansion

Look for the statement in a textbook on Fourier series.

## Sources

The statement and its proof are derived here from the linked results on $C^1$ functions.
