# Dirichlet energy of a harmonic extension on a half-annulus

On the upper half-annulus $a<r<b$, $0<\theta<\pi$, let the inner semicircle and both straight edges have zero Dirichlet data. Give the outer semicircle real data $g\in L^2(0,\pi)$ with sine coefficients $c_n=(2/\pi)\int_0^\pi g(\theta)\sin(n\theta)\,d\theta$. Write $L=\log(b/a)$. For the harmonic extension obtained by separation of variables, the energy (without a factor $1/2$) is

$$
\int |\nabla u|^2\,dA=\frac{\pi}{2}\sum_{n\ge1} n\coth(nL)|c_n|^2,
$$

allowing $+\infty$. The outer trace is taken in the radial $L^2$ sense. In particular the energy is finite if and only if $\sum n|c_n|^2<\infty$.

For Ivrii’s example $a=1$, $b=2$, $g(\theta)=\pi-\theta$, the energy of the first $N$ modes is $2\pi\log N+O(1)$. The harmonic solution with those data on the open arcs has infinite Dirichlet energy; assigning a different value at the corner cannot remove the divergence.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonicity is required in the open half-annulus. The data on open edges do not prescribe a common continuous value at a corner.
- [Dirichlet form of a gradient operator](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/gradient-form.md): the energy here is the squared $L^2$ norm of the gradient with respect to ordinary planar area, also defined as a nonnegative integral when infinite.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the interval basis to $(0,\pi)$. In the variable $s=\log(r/a)$ the harmonic equation is $u_{ss}+u_{\theta\theta}=0$, and the area and gradient scale factors cancel: the energy becomes $\int_0^L\int_0^\pi(|u_s|^2+|u_\theta|^2)\,d\theta\,ds$. The separated extension is $\sum_{n\ge1}c_n H_n(s)\sin(n\theta)$ with $H_n(s)=\sinh(ns)/\sinh(nL)$. Indeed $H_n(0)=0$, $H_n(L)=1$ and $H_n^{\prime\prime}=n^2H_n$. The coefficients are square-summable. On any closed substrip bounded away from $s=L$, exponential decay permits termwise differentiation of all orders. As $s\uparrow L$, the multipliers tend to one and are bounded by one, so the traces converge to $g$ in $L^2$ by Parseval.
- [Orthonormality of the sine basis on the unit interval](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md): at each $0<s<L$ both the sines and the positive-frequency cosines are mutually orthogonal, with squared norm $\pi/2$ (the cosine case follows by the product-to-sum identity). The angular integral of the squared gradient is therefore $(\pi/2)\sum |c_n|^2[(H_n^\prime)^2+n^2H_n^2]$. All summands are nonnegative, so monotone convergence permits integration in $s$. The bracket is $(H_nH_n^\prime)^\prime$, whose integral is $n\coth(nL)$. Since $1<\coth(nL)\le\coth L$, the finiteness criterion follows.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the radial trace estimate above, the squared error in mode $n$ is bounded by $|c_n|^2$, a summable majorant independent of $s$. For the ramp the coefficient integral gives $c_n=2/n$ by integration by parts. The energy of its $N$-mode truncation is $2\pi\sum_{n=1}^N\coth(n\log2)/n$. The correction to the harmonic sum is bounded uniformly because $\coth(n\log2)-1=2/(4^n-1)$. Comparing the harmonic sum with the integral of $1/x$ gives the stated logarithmic growth. The coefficients are unchanged by alteration at a single boundary point.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=243), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, (6.5.13)–(6.5.14) and worked Example 6.5.1, printed pp. 233–234. Ivrii computes the harmonic modes for a ramp on the outer semicircle. The general energy identity, the finite-energy criterion and the logarithmic divergence for the ramp are deductions from the separated expansion.
