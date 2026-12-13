# Sharp mean-square continuation to confocal ellipses

Fix $0<s<S$. Let $f$ be complex holomorphic on a neighborhood of the closed filled ellipse with foci $\pm1$ and semiaxes $\cosh S,\sinh S$. For $0\le t\le S$ measure

$$
 M(t)=\frac1{2\pi}\int_0^{2\pi}|f(\cosh(t+i\theta))|^2\,d\theta.
$$

This is the mean in the **elliptic angle**, not normalized arclength. At $t=0$ it is the arcsine-weighted mean on the focal segment $[-1,1]$. What values can $M(s)$ take if $A=M(0)$ and $B=M(S)$ are fixed?

Apart from $A=B=0$ (zero function on the ellipse), the feasible pairs are precisely $0<A\le B$. Write $q=B/A$, $X_n=\cosh(2nS)$ and $Y_n=\cosh(2ns)$ for $n\ge0$. Choose the unique $m\ge0$ with $X_m\le q<X_{m+1}$, and put $\tau=(q-X_m)/(X_{m+1}-X_m)$. The attained sharp upper bound is

$$
 M(s)\le M_*:=A\big((1-\tau)Y_m+\tau Y_{m+1}\big).
$$

Write $T_n$ for the first-kind Chebyshev polynomial, $T_0=1$. All maximizers have only degrees $m,m+1$: their segment mean-square contributions are $A(1-\tau)$ and $A\tau$, respectively, with arbitrary complex phases. At a knot $q=X_m$ only degree $m$ is present. If $q=1$ the only functions are constants and the range is $\{A\}$. If $q>1$ the full range is **$(A,M_*]$**; the lower endpoint is an infimum and no function with these data attains it.

There is a quantitative estimate too. Let $\ell$ be the affine function through $(X_m,Y_m)$ and $(X_{m+1},Y_{m+1})$. Define $g_m$ as the smaller of $\ell(X_{m+2})-Y_{m+2}$ and $\ell(X_{m-1})-Y_{m-1}$, omitting the second term for $m=0$. Then $g_m>0$. The squared distance in segment arcsine $L^2$ from $f$ to $\operatorname{span}_{\mathbb C}\{T_m,T_{m+1}\}$ is at most $(M_*-M(s))/g_m$.

## Depends on

- [Open Bernstein ellipse](bernstein-ellipse.md): the ellipse at parameter $t>0$ is the boundary of the Bernstein ellipse with parameter $e^t$. Its parametrization $\cosh(t+i\theta)$ equals $J(e^{t+i\theta})$, where $J(w)=(w+w^{-1})/2$. At $t=0$ it reduces to $\cos\theta$; substitution on the two half-circles gives measure $dx/(\pi\sqrt{1-x^2})$.
- [Chebyshev coefficients](cheb-coeff.md): use the normalization $f=\sum_{n\ge0}a_nT_n$ without a half multiplying $a_0$. Thus the coefficient of the constant term is the angular mean of $f(\cos\theta)$ and, for $n>0$, $a_n$ is twice its cosine moment.

## Proof depends on

- [Laurent expansion on an annulus](../../complex-analysis/cauchy-theory/laurent-expansion.md): put $F(w)=f(J(w))$. The compact annulus $e^{-S}\le |w|\le e^S$ maps into the closed filled ellipse. Since $f$ is holomorphic in an open neighborhood, $F$ is holomorphic on $e^{-S'}<|w|<e^{S'}$ for some $S'>S$ by compactness. Its Laurent series there is invariant under $w\mapsto w^{-1}$: the coefficients at $n$ and $-n$ agree by uniqueness (equivalently integrate on the unit circle and reverse the angle). At radii strictly beyond the original closed annulus, absolute convergence bounds the positive and negative tails, so the series is uniformly absolutely convergent on the original annulus. Since $T_n(J(w))=(w^n+w^{-n})/2$ for $n\ge1$ by the recurrence $T_{n+1}=2zT_n-T_{n-1}$, these paired coefficients give the Chebyshev expansion there. Its coefficients agree with the stated normalization by integration at $|w|=1$.
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): in the chosen angular measure the $n$th mode for $n>0$ is $(e^{nt}e^{in\theta}+e^{-nt}e^{-in\theta})/2$. The positive and negative Fourier indices supporting different degrees are disjoint, and neither occurs in the constant mode. Thus the Chebyshev modes are orthogonal at every $t$, including the segment, even for complex coefficients. For $n>0$ their squared norms are $(e^{2nt}+e^{-2nt})/4=\cosh(2nt)/2$. Put $w_0=|a_0|^2$ and $w_n=|a_n|^2/2$ for $n>0$. Parseval now gives $M(t)=\sum_{n\ge0} w_n\cosh(2nt)$. In particular $A=\sum w_n$, $B=\sum w_n X_n$, and if $A=0$ all terms vanish. For $A>0$ the numbers $p_n=w_n/A$ are probabilities with mean $\sum p_n X_n=q$. Hence $q\ge1$, and equality requires the constant degree alone. Conversely every finitely supported probability on the degrees can be realized by taking $|a_0|=\sqrt{A p_0}$ and $|a_n|=\sqrt{2A p_n}$ for $n>0$, with arbitrary phases. In particular probabilities $1-\tau,\tau$ at the indicated two degrees prove feasibility of every stated pair.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): let $\alpha=s/S\in(0,1)$ and $H(x)=\cosh(\alpha\operatorname{arcosh}x)$ for $x\ge1$. The points $(X_n,Y_n)$ lie on this strictly concave increasing curve. Indeed $H'(\cosh u)=\alpha\sinh(\alpha u)/\sinh u$ for $u>0$, with finite limit $\alpha^2$ at zero in the $u$ variable. The logarithmic derivative of this positive ratio is $\alpha\coth(\alpha u)-\coth u<0$, because $v\coth v$ strictly increases for $v>0$: its derivative has numerator $\sinh v\cosh v-v$, positive by differentiation from zero. Consequently successive secant slopes of the points strictly decrease, including the first interval from $X_0=1$.

The chord line $\ell$ through the two bracketing nodes therefore lies strictly above every other node: to the left the intervening secants have greater slope, to the right smaller slope. In each direction its vertical excess over the nodes increases strictly as one goes farther out. This gives $g_m$ as the smallest positive excess. Since $\ell$ is affine, $\sum p_n\ell(X_n)=\ell(q)$; convergence follows from the finite mean $q$. We obtain the exact loss identity

$$
 M_*-M(s)=\sum_{n\notin\{m,m+1\}}w_n\big(\ell(X_n)-Y_n\big).
$$

It proves the claimed bound and equality conditions: all other weights must vanish, and the two remaining weights are uniquely fixed by $A,B$. In particular at a knot the second weight is zero. Orthogonality on the segment shows that the sum of the omitted weights is precisely the stated squared approximation error, proving the concentration estimate.
- [Chebyshev coefficients of a basis polynomial](cheb-coeff-t.md): to see the other end of the range, suppose $q>1$. Some positive degree must carry mass, so $M(s)>A$. Choose $N$ so large that $X_N>q$ and use just degrees $0$ and $N$, with weight proportions $1-(q-1)/(X_N-1)$ and $(q-1)/(X_N-1)$. The resulting polynomial has the same two boundary means, and its ratio $M(s)/A$ equals $1+(q-1)(Y_N-1)/(X_N-1)$. This tends to one since $s<S$. Given any intermediate value strictly between $A$ and $M_*$, choose such an $N$ giving a smaller value, then take a convex combination of its probability vector with the maximizing probability vector. This preserves the two constraints and interpolates the intermediate mean linearly. Realize that finite weight list by a polynomial as above: the mixing here is of **squared coefficients**, not of the functions. This proves all attainable values, while ruling out attainment at the lower endpoint.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=234), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.4, (6.3.10), printed p. 224, and Remark 6.3.3(b), printed p. 226, for the confocal elliptic coordinates and their complex parametrization. The orthogonal angular mean-square decomposition, the sharp two-degree bound and its equality cases, the full attainable interval and the near-maximizer estimate are deductions here.
