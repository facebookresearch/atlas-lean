# Half-integer sine series for constant, linear and parabolic data

On $0<x<\pi$, expand each of $f_0(x)=1$, $f_1(x)=x$ and $f_2(x)=x(\pi-x)$ in the sine system with frequencies $k_n=n+1/2$, $n=0,1,\ldots$. In $L^2(0,\pi)$ the expansion is $f_j(x)=\sum_{n\ge0} b_{j,n}\sin(k_nx)$, where

$$
b_{0,n}=\frac{2}{\pi k_n},\qquad b_{1,n}=\frac{2(-1)^n}{\pi k_n^2},\qquad b_{2,n}=\frac{4}{\pi k_n^3}-\frac{2(-1)^n}{k_n^2}.
$$

Pointwise the sum agrees with the polynomial on $(0,\pi]$. At $0$ every series sums to zero; in particular the constant datum is not recovered there. The graphs on the rest of the line are obtained by reflecting evenly across $\pi$, reflecting oddly across $0$, and repeating with period $4\pi$. At the jumps of the extension of $1$, namely $x=2m\pi$ for $m\in\mathbb Z$, the sum is zero.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): here the squared norm is the integral of the squared modulus over the interval in Lebesgue measure; a value at one endpoint does not affect the $L^2$ expansion.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): scale the sine basis to $(0,2\pi)$ and reflect the datum evenly about $\pi$. In the sine basis on the doubled interval, reflection sends $\sin(jx/2)$ to $(-1)^{j+1}\sin(jx/2)$. Hence only odd $j$ remain; their restrictions give all the needed modes. Each has squared norm $\pi/2$ on $(0,\pi)$, so $b_{j,n}=(2/\pi)\int_0^\pi f_j(x)\sin(k_n x)\,dx$.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): put $k=k_n$ and use $\cos(k\pi)=0$, $\sin(k\pi)=(-1)^n$. For the constant datum the integral is $1/k$; integration by parts for $x$ gives $(-1)^n/k^2$. For the parabola both value traces vanish, so two integrations by parts give $f_2^\prime(\pi)(-1)^n/k^2-k^{-2}\int_0^\pi f_2^{\prime\prime}(x)\sin(kx)\,dx$. Substituting $f_2^\prime(\pi)=-\pi$ and $f_2^{\prime\prime}=-2$ gives both terms in its coefficient.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md): the reflected $4\pi$-periodic functions are piecewise smooth. Rescale the pointwise Fourier convergence theorem to this period. The symmetric Fourier sums reduce to the indicated sine sums, which converge to the mean of the one-sided values. Reflection at $\pi$ preserves values even when the derivative changes sign. At $0$ the two one-sided values are opposites, and the same applies at every translate by $2\pi$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=174), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §§4.3–4.5, Problem 6(a)–(c), printed p. 164. The three expansions and the graphs of their sums are posed as an exercise in Problem 6(a)–(c), printed p. 164. See §4.5.4, (4.5.14)–(4.5.17), pp. 160–161, for the even-then-odd reflection and coefficient normalization, and Theorem 4.4.4, p. 156, for the values at jumps.
