# Exact tip gradient and integrability threshold for a harmonic slit-disk solution

On the slit disk $0<r<1$, $-\pi<\theta<\pi$, consider the bounded harmonic solution with value $1-r$ on both slit faces and zero on the outer circle, continuous up to the tip. Then as $r\downarrow0$, uniformly in angle,

$$
u(r,\theta)=1-\frac{16}{3\pi}\sqrt r\cos(\theta/2)+r\cos\theta+O(r^{3/2}),\qquad
|\nabla u(r,\theta)|=\frac{8}{3\pi\sqrt r}+O(1).
$$

In particular the pointwise exponent at the tip is exactly $1/2$: $|u(r,\theta)-1|=O(\sqrt r)$ and no larger power works uniformly. On every truncated slit disk $0<r<r_0<1$, the gradient belongs to $L^p$ for $1\le p<4$, but not to $L^4$ or to any higher $L^p$. At $p=4$ the integral diverges logarithmically.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): the Laplacian vanishes on the open slit disk; no differentiability at the boundary tip is assumed.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use planar area $r\,dr\,d\theta$ and the Euclidean magnitude of the gradient.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): subtract the harmonic lift $1+r\cos\theta=1+x$. The correction vanishes on both slit faces and has even outer data $-(1+\cos\theta)$. The interval Dirichlet sine basis, rescaled to $(-\pi,\pi)$ and restricted to its even modes, gives $\cos(k\theta)$, $k=n+1/2$, $n\ge0$, each of squared angular norm $\pi$. The coefficient is $c_n=-(2/\pi)\int_0^\pi(1+\cos t)\cos(kt)\,dt=2(-1)^n/[\pi k(k^2-1)]$ by the cosine product rule. In particular $c_0=-16/(3\pi)$, as also follows directly since the integrand for $c_0$ is nonnegative. The coefficients are absolutely summable, so the series equals the continuous outer data everywhere by completeness.
- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md): the bounded radial factor for the squared angular frequency $k^2$ is $r^k$: the radial equation is $r^2R^{\prime\prime}+rR^\prime-k^2R=0$. Thus the correction is $\sum c_n r^k\cos(k\theta)$. The terms are harmonic and the series and its derivatives converge on interior compact sets. It meets the stated boundary data, including at the tip; the maximum principle gives uniqueness among continuous solutions on the closed cut domain. For $r\le1/2$ the terms with $n\ge1$ sum to $O(r^{3/2})$, and their polar gradient components sum to $O(r^{1/2})$, since each differentiated term is bounded by $k|c_n|r^{k-1}$. These bounds are independent of angle.
- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md): in the orthonormal radial and angular directions the gradient components are $\partial_r u$ and $r^{-1}\partial_\theta u$. For $\sqrt r\cos(\theta/2)$ their squared sum is $1/(4r)$ at every angle. The lift has gradient of norm one. The reverse triangle inequality now gives the claimed uniform gradient asymptotic. On the ray $\theta=0$ the leading square-root term of $u-1$ is nonzero. The gradient is comparable to $r^{-1/2}$ near the tip, and bounded uniformly on $\varepsilon\le r\le r_0$ by the differentiated series. Hence integrability is exactly that of $\int_0^{r_0}r^{1-p/2}\,dr$, including the logarithmic endpoint.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=244), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5, Example 6.5.2, printed pp. 234–235. The lift, half-integer expansion and coefficient integral come from this worked example. The coefficients are evaluated here from that integral. The uniform gradient equivalent and its sharp integrability threshold are deductions.
