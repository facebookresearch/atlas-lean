# Neumann tent data on a modified Helmholtz strip

On $0<x<1$, $y\in\mathbb R$, solve $u_{xx}+u_{yy}-4u=0$ with $u_x(0,y)=0$ and $u_x(1,y)=\max(1-|y|,0)$. Among bounded real functions that are $C^2$ inside and $C^1$ up to the edges, the unique solution is

$$u(x,y)=\int_{\mathbb R}\cos(2\pi k y)\,T(k)\,\frac{\cosh(x\lambda(k))}{\lambda(k)\sinh\lambda(k)}\,dk,\qquad \lambda(k)=\sqrt{4+4\pi^2k^2},$$

where $T(k)=(\sin(\pi k)/(\pi k))^2$ for $k\ne0$ and $T(0)=1$. The edge derivatives are taken in the positive $x$ direction on both sides.

## Depends on

- [Nondivergence-form second-order operator](is-nondivergence-form.md): the equation is $Lu=0$ for the real operator $L=-\partial_{xx}-\partial_{yy}+4$.

## Proof depends on

- [Fourier inversion formula](../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): for $g(y)=\max(1-|y|,0)$ the transform with phase $-2\pi i k y$ is $2\int_0^1(1-y)\cos(2\pi k y)\,dy=T(k)$ by integration by parts, with value one at zero. Both $g$ and $T$ are integrable and $g$ is continuous, so inversion recovers $g$ everywhere. The real part of the inverse kernel is the cosine in the statement. For frequency $k$, the factor $M(x,k)=\cosh(x\lambda)/(\lambda\sinh\lambda)$ satisfies $M_{xx}=\lambda^2 M$, $M_x(0,k)=0$ and $M_x(1,k)=1$.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): since $\lambda\ge2$, we have $|M|\le\coth(2)/\lambda$ and $|M_x|\le1$ for $0\le x\le1$. Thus the integrand and each first derivative are dominated by a constant times $T$, yielding boundedness and continuous first derivatives up to the edges (one-sided there by the same difference quotient bounds). On $x\le1-\delta$ with $\delta>0$, the hyperbolic ratios have the extra factor $O(e^{-\delta\lambda})$; it dominates the frequency powers from the second derivatives. Differentiating inside gives $u_{xx}+u_{yy}-4u=0$ and the multiplier traces give the two edge derivatives.
- [Weak maximum principle for nondivergence-form uniformly elliptic operators](weak-maximum-principle-for-nondivergence-elliptic.md): for the difference $v$ of two solutions set $B(x,y)=(1+(x-\tfrac12)^2)\cosh y$. Then $LB=(3(1+(x-\tfrac12)^2)-2)\cosh y>0$ and $B$ has positive outward derivative on both vertical edges. For $\varepsilon>0$, on a sufficiently tall rectangle $[0,1]\times[-R,R]$, $v-\varepsilon B<0$ at the horizontal ends by boundedness. A positive maximum must occur on the boundary by the weak maximum principle; it cannot occur on an open vertical edge, since the outward derivative there is strictly negative. Thus $v\le\varepsilon B$ on each such rectangle. Apply this also to $-v$ and let $\varepsilon\downarrow0$ at each fixed point.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 5.3, Problem 8, printed p. 208. Finding the bounded strip solution as a Fourier integral is posed as an exercise in Problem 8. The calculation uses cycles per unit length, and the proof supplies the bounded uniqueness argument.
