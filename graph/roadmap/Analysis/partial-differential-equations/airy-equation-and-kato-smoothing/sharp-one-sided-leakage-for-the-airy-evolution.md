# Sharp one-sided leakage for the Airy evolution

Let $U(t)$ be the unitary evolution on $L^2(\mathbb R)$ for $u_t=u_{xxx}$ and $t>0$. Extend a datum on $[0,\infty)$ by zero, evolve it, and observe the result on $(-\infty,-d]$, $d>0$. Denote this operator between the two half-line $L^2$ spaces by $T_{t,d}$. Put $\ell=(3t)^{1/3}$ and $D=d/\ell$. Its sharp leakage, measured as an operator norm, satisfies

$$
 \|T_{t,d}\|=\frac{e^{-2D^{3/2}/3}}{4\sqrt\pi\,D^{3/4}}\big(1+O(D^{-3/2})\big)\qquad(D\to\infty).
$$

The implied constant is absolute for $D\ge1$. This is a bound on the **norm ratio**; the supremal fraction of squared $L^2$ mass observed is its square. The direction matters: for the stated sign the decaying tail is to the left of the initial support.

More precisely use the unitary coordinates $f\mapsto\sqrt\ell\, f(\ell y)$ on the input and $u\mapsto\sqrt\ell\,u(-d-\ell x)$ on the output, with $x,y\ge0$. Call the resulting operator $H_D$. On each copy of $L^2(0,\infty)$ set $(W_D h)(X)=D^{-1/4}h(X/\sqrt D)$, and set $g(X)=e^{-X}$. Then

$$
 \left\|2\sqrt\pi\, D^{3/4}e^{2D^{3/2}/3}W_DH_DW_D^{-1}-g\langle g,\cdot\rangle\right\|_{\rm HS}\le C D^{-3/2},
$$

with an absolute $C$ and inner product linear in the second argument. The limiting kernel is $e^{-X-Y}$: the relevant physical spatial scale on either side is $\ell/\sqrt D$.

## Depends on

- [Fourier solution of the Airy equation](airy-solution.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)

## Proof depends on

- [Cauchy–Goursat theorem for rectangles](../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Operators determined by square-integrable kernels](../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.2, (3.B.6), printed p. 117, for the sign of the linear evolution and its cubic similarity scaling. The main result is derived here.
