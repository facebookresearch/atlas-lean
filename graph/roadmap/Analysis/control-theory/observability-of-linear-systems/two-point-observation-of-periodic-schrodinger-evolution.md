# Two-point observation of periodic Schrödinger evolution

For the free equation $i u_t=-u_{xx}$ on the circle of length $2\pi$, observe the **complex amplitudes** at $x=0$ and $x=\delta$ for one full time period $0\le t\le2\pi$. Use probability measure $dx/(2\pi)$ in space and $dt/(2\pi)$ in time. Write the initial datum as $f=\sum_{k\in\mathbb Z}a_ke^{ikx}\in L^2$ and put $\alpha=\delta/\pi$. For polynomials define $J_\delta(f)$ as the time integral of $|u(t,0)|^2+|u(t,\delta)|^2$ with the normalized measure. The two time traces extend continuously in $L^2$ to all initial data; $J_\delta$ is the squared norm of this observation, not a choice of point values for an arbitrary spatial $L^2$ representative.

For each $n\ge1$ the observation Gramian of the pair $(a_n,a_{-n})$, the Hermitian $2\times2$ matrix $G_n$ with $J_\delta(a_ne^{inx}+a_{-n}e^{-inx})=\bar a^{\,T}G_n a$ for $a=(a_n,a_{-n})^T$, has eigenvalues $2\pm 2|\cos(n\delta)|$. The constant spatial mode has weight $2$: $J_\delta(a_0)=2|a_0|^2$. For $s\ge0$ define $\|f\|_{H^{-s}}^2=\sum_k(1+k^2)^{-s}|a_k|^2$. The largest constant in $J_\delta(f)\ge c_s\|f\|_{H^{-s}}^2$ is

$$
 c_s=\min\left\{2,\inf_{n\ge1}(1+n^2)^s\big(2-2|\cos(n\delta)|\big)\right\}.
$$

It is positive exactly when $\inf_{n\ge1} n^s\operatorname{dist}(n\alpha,\mathbb Z)>0$. Observation determines $f$ uniquely exactly for irrational $\alpha$, but **no separation** gives a positive $c_0$. In fact no placement has $c_s>0$ for $s<1$. The loss of one derivative is achievable: $\alpha=(\sqrt5-1)/2$ gives $c_1>0$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Observability Gramian of a time-varying linear system](observability-gramian-time-varying.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)

## Expansion

A good expansion links:

- The solution of $iu_t=-u_{xx}$ on the circle with trigonometric-polynomial datum is $\sum_ka_ke^{ikx-ik^2t}$, and it is the only classical solution; no page yet.
- The time traces at $0$ and $\delta$ as expansions in the distinct exponentials $e^{-in^2t}$, giving $J_\delta(f)=2|a_0|^2+\sum_{n\ge1}\bar a^{\,T}G_na$ through [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md).
- Extension of a bounded linear map from a dense subspace to the whole space; no page yet.
- [Observability Gramian of a time-varying linear system](observability-gramian-time-varying.md), for the Gramian $G_n$ of each frequency pair.
- The bounds $4\,\operatorname{dist}(x,\mathbb Z)^2\le2-2|\cos(\pi x)|\le\pi^2\operatorname{dist}(x,\mathbb Z)^2$ for real $x$; no page yet.
- Dirichlet's approximation theorem: for every $N\ge1$ some $1\le n\le N$ has $\operatorname{dist}(n\alpha,\mathbb Z)<1/N$; no page yet.
- For $\alpha=(\sqrt5-1)/2$, $n\operatorname{dist}(n\alpha,\mathbb Z)\ge1/(\sqrt5+1/2)$ for all $n\ge1$; no page yet.
- [Uniqueness of Fourier coefficients in L²](../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md), for uniqueness when $\alpha$ is irrational.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for the complex periodic Fourier series and its coefficients, the convention the statement uses. The main result is derived here.
