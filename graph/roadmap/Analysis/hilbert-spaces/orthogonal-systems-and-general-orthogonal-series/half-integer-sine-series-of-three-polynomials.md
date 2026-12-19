# Half-integer sine series for constant, linear and parabolic data

On $0<x<\pi$, expand each of $f_0(x)=1$, $f_1(x)=x$ and $f_2(x)=x(\pi-x)$ in the sine system with frequencies $k_n=n+1/2$, $n=0,1,\ldots$. In $L^2(0,\pi)$ for Lebesgue measure the expansion is $f_j(x)=\sum_{n\ge0} b_{j,n}\sin(k_nx)$, where

$$
b_{0,n}=\frac{2}{\pi k_n},\qquad b_{1,n}=\frac{2(-1)^n}{\pi k_n^2},\qquad b_{2,n}=\frac{4}{\pi k_n^3}-\frac{2(-1)^n}{k_n^2}.
$$

Pointwise, the sum of a series at $x$ means the limit of its partial sums $\sum_{n=0}^{N-1} b_{j,n}\sin(k_nx)$ as $N\to\infty$, taken in this order. The sum agrees with the polynomial on $(0,\pi]$. At $0$ every series sums to zero; in particular the constant datum is not recovered there. The graphs on the rest of the line are obtained by reflecting evenly across $\pi$, reflecting oddly across $0$, and repeating with period $4\pi$. At the jumps of the extension of $1$, namely $x=2m\pi$ for $m\in\mathbb Z$, the sum is zero.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Convergence of a series in order](../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md)

## Expansion

A good expansion links:

- A page stating that the functions $\sin(k_nx)$, $n\ge0$, are pairwise orthogonal in $L^2(0,\pi)$, each with squared norm $\pi/2$.
- A page stating that these functions, normalized, form a Hilbert basis of $L^2(0,\pi)$.
- A page defining the extension of a function on $(0,\pi)$ that is even across $\pi$, odd across $0$ and $4\pi$-periodic (for the even-then-odd reflection, Ivrii, §4.5.4, (4.5.14)–(4.5.17), pp. 160–161).
- A page stating that a bounded function that is monotone on each open interval of a finite partition of a compact interval has bounded variation there.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=174), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.4, (4.5.14)–(4.5.17), pp. 160–161, for the sine system with half-integer frequencies, and for the even-then-odd reflection. Problems to §§4.3–4.5, Problem 6(a)–(c), printed p. 164, poses these three expansions as an exercise and gives no answer. The main result is derived here.
