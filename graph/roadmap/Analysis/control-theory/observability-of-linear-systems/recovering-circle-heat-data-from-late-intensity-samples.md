# Recovering circle heat data from late intensity samples

This is an observability problem for a linear evolution, the circle heat equation, with a nonlinear output: the squared modulus of the temperature. On $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with $d\mu=dx/(2\pi)$, let $u_f(t)$ be the solution of $u_t=\kappa u_{xx}$ from $f\in L^2(\mu;\mathbb C)$ with **known** $\kappa>0$: with $a_n=\int f(x)e^{-inx}\,d\mu(x)$, at each $t>0$ it is the continuous function $u_f(t,x)=\sum_{n\in\mathbb Z}a_ne^{-\kappa n^2t}e^{inx}$, and point values refer to this function. Let $S\subset\mathbb T$ have an accumulation point and let $t_j>0$ be any sequence tending to infinity. The observations (the record of $f$) are the exact point values $|u_f(t_j,x)|^2$ for every $j$ and $x\in S$.

Two initial data $f,g$ give the same observations **if and only if** there is a constant $\gamma$, $|\gamma|=1$, such that $g=\gamma f$ or $g=\gamma\overline f$ almost everywhere. The choice of conjugation and phase is global, not a separate choice at each angle or frequency. For real initial data the ambiguity is just one global sign, and already **one** positive-time snapshot on $S$ suffices within this real class. A single snapshot need not suffice for complex data even if observed on the entire circle.

Here is what the late samples identify in Fourier coordinates. With the coefficients $a_n$ above, they determine for all $n,m\in\mathbb Z$ the entries

$$
 H_{nm}=\tfrac12\big(a_n\overline{a_m}+\overline{a_{-n}}a_{-m}\big).
$$

These are the two-variable Fourier coefficients, in the basis $e^{inx}e^{-imy}$, of the real kernel $\operatorname{Re}(f(x)\overline{f(y)})$. They need not determine the unsymmetrized products. Even modulo the exact ambiguity, inversion is discontinuous at the zero record, when records carry the supremum norm of the sampled intensities and initial data carry the quotient distance $\inf_{|\gamma|=1}\min(\|g-\gamma f\|_2,\|g-\gamma\overline f\|_2)$ of $L^2(\mu)$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Equal circle heat intensities on a set with an accumulation point are equal everywhere](../../harmonic-analysis/fourier-series/heat-evolution-on-the-circle/circle-heat-intensities-equal-on-an-accumulating-set.md): one snapshot on $S$ gives the intensity on the whole circle.
- [Fourier coefficients of a circle heat intensity](../../harmonic-analysis/fourier-series/heat-evolution-on-the-circle/fourier-coefficients-of-a-circle-heat-intensity.md): the $k$-th coefficient is $\sum_{q\ge0}D_{k,q}e^{-\kappa qt}$ with $D_{k,q}=\sum_{n-m=k,\ n^2+m^2=q}a_n\overline{a_m}$ and $\sum_q|D_{k,q}|\le\|a\|_{\ell^2}^2$; each $D_{k,q}$ is $2H_{nm}$, or $H_{n,-n}$ when $n=-m$.
- [Two families in $\mathbb R^d$ with the same Gram matrix differ by one orthogonal map](../../hilbert-spaces/inner-product-spaces-and-their-completions/families-with-the-same-gram-matrix-differ-by-an-orthogonal-map.md): with $d=2$.
- [The functions $1$, $\sqrt2\cos(nx)$, $\sqrt2\sin(nx)$ form an orthonormal basis of real $L^2$ of the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/real-trigonometric-orthonormal-basis-of-the-circle.md)
- The values of $\sum_{q\ge0}D_qe^{-\kappa qt}$, with $\sum_q|D_q|<\infty$, along times tending to infinity determine every $D_q$; applied to each $k$ with $D_q=D_{k,q}$ (plain text).

## Expansion

- Link a page stating that the values of $\sum_{q\ge0}D_qe^{-\kappa qt}$, with $\sum_q|D_q|<\infty$, along a sequence of times tending to infinity determine every $D_q$.
- Check the complex Fourier modes against Victor Ivrii, *Partial Differential Equations*, §4.5, (4.5.18)–(4.5.22), printed p. 162, and the decay of separated heat modes against §6.1.1, (6.1.4)–(6.1.5), printed p. 209.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22), printed p. 162, for complex Fourier modes and their coefficients; §6.1.1, (6.1.4)–(6.1.5), printed p. 209, for the time decay of separated heat modes. The main result is derived here.
