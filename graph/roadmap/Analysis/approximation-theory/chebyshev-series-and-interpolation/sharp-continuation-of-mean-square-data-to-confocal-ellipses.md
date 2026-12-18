# Sharp mean-square continuation to confocal ellipses

Fix $0<s<S$. Let $f$ be complex holomorphic on a neighborhood of the closed filled ellipse with foci $\pm1$ and semiaxes $\cosh S,\sinh S$. For $0\le t\le S$ measure

$$
 M(t)=\frac1{2\pi}\int_0^{2\pi}|f(\cosh(t+i\theta))|^2\,d\theta.
$$

This is the mean in the **elliptic angle**, not normalized arclength. At $t=0$ it is the mean on the focal segment $[-1,1]$ for the arcsine probability measure $dx/(\pi\sqrt{1-x^2})$. What values can $M(s)$ take if $A=M(0)$ and $B=M(S)$ are fixed?

Apart from $A=B=0$ (zero function on the ellipse), the feasible pairs are precisely $0<A\le B$. Write $q=B/A$, $X_n=\cosh(2nS)$ and $Y_n=\cosh(2ns)$ for $n\ge0$. Choose the unique $m\ge0$ with $X_m\le q<X_{m+1}$, and put $\tau=(q-X_m)/(X_{m+1}-X_m)$. The attained sharp upper bound is

$$
 M(s)\le M_*:=A\big((1-\tau)Y_m+\tau Y_{m+1}\big).
$$

Write $T_n$ for the first-kind Chebyshev polynomial, $T_0=1$. All maximizers have only degrees $m,m+1$: their segment mean-square contributions are $A(1-\tau)$ and $A\tau$, respectively, with arbitrary complex phases. At a knot $q=X_m$ only degree $m$ is present. If $q=1$ the only functions are constants and the range is $\{A\}$. If $q>1$ the full range is **$(A,M_*]$**; the lower endpoint is an infimum and no function with these data attains it.

There is a quantitative estimate too. Let $\ell$ be the affine function through $(X_m,Y_m)$ and $(X_{m+1},Y_{m+1})$. Define $g_m$ as the smaller of $\ell(X_{m+2})-Y_{m+2}$ and $\ell(X_{m-1})-Y_{m-1}$, omitting the second term for $m=0$. Then $g_m>0$. The squared distance in $L^2([-1,1],dx/(\pi\sqrt{1-x^2}))$ from $f$ to $\operatorname{span}_{\mathbb C}\{T_m,T_{m+1}\}$ is at most $(M_*-M(s))/g_m$.

## Depends on

- [Open Bernstein ellipse](bernstein-ellipse.md)
- [Chebyshev coefficients](cheb-coeff.md)

## Proof depends on

- [Laurent expansion on an annulus](../../complex-analysis/cauchy-theory/laurent-expansion.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md)
- [Chebyshev coefficients of a basis polynomial](cheb-coeff-t.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=234), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.4, (6.3.10), printed p. 224, and Remark 6.3.3(b), printed p. 226, for the confocal elliptic coordinates and their complex parametrization. The main result is derived here.
