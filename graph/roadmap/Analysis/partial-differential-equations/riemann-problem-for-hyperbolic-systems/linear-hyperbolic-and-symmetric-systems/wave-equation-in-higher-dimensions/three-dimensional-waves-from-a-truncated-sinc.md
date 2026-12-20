# Three-dimensional waves from a sinc profile cut off at its first zero

On $\mathbb R^3$ with unit wave speed, let $h(r)=\sin(r)/r$ for $0<r<\pi$, $h(0)=1$, and $h(r)=0$ for $r\ge\pi$. Define the odd function $H(s)=\sin(s)$ on $|s|<\pi$ and zero elsewhere, and its even primitive $P(s)=1-\cos(\min(|s|,\pi))$. For $r=|x|>0$ and every real $t$, radial solutions of $u_{tt}=\Delta u$ with initial data $(u,u_t)=(h,0)$ and $(0,h)$, respectively, are

$$u_D(r,t)=\frac{H(r+t)+H(r-t)}{2r},\qquad u_V(r,t)=\frac{P(r+t)-P(r-t)}{2r}.$$

These are solutions in the distributional sense: writing $u(x,t)$ for $u_D(|x|,t)$ or $u_V(|x|,t)$, defined for $x\ne0$, for every smooth compactly supported function $\varphi$ on $\mathbb R^3\times\mathbb R$,

$$\int_0^\infty\int_{\mathbb R^3}u\,(\varphi_{tt}-\Delta\varphi)\,dx\,dt=\int_{\mathbb R^3}\bigl(u_1(x)\varphi(x,0)-u_0(x)\varphi_t(x,0)\bigr)\,dx,$$

where $(u_0,u_1)$ is $(h(|x|),0)$ for $u_D$ and $(0,h(|x|))$ for $u_V$, and the same holds with the time integral over $t\le0$ and the right-hand side negated; in particular $u_{tt}=\Delta u$ holds in the distributional sense on all of $\mathbb R^3\times\mathbb R$. No classical regularity is asserted on the fronts, the spheres where $|r+t|=\pi$ or $|r-t|=\pi$. Both vanish when $|r-|t||>\pi$. At fixed $t$ the radial limit as $r\downarrow0$ is $H(t)$ for $u_V$, and for $u_D$ it is $\cos t$ if $|t|<\pi$, zero if $|t|>\pi$, and $-1/2$ if $|t|=\pi$. The last value is a spatial limit at fixed time, not a joint continuity claim.

## Depends on

- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md): the radius is the Euclidean distance from the origin.
- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md): the wave equation $u_{tt}=\Delta u$ with displacement and velocity data; here the solutions are distributional, not classical.
- [Test function on an open set](../../../weak-solutions-of-elliptic-equations/is-test-function-on.md): the wave equation in the distributional sense is tested against smooth compactly supported space-time functions.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../../wave-equation-on-the-line/d-alembert-s-formula.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- Laplacian of a radial function on $\mathbb R^3$ (no page yet): for $g\in C^2(0,\infty)$, $\Delta\,g(|x|)=g''(r)+2g'(r)/r$ at $x\ne0$.
- Smooth spherical waves (no page yet): for $G\in C^\infty(\mathbb R)$, $\big(G(t+r)-G(t-r)\big)/r$ solves $v_{tt}=\Delta v$ classically off $x=0$.
- Weak initial-value identity for smooth spherical waves (no page yet): such $v$ satisfies the half-time identities of the statement with its own initial values $v(x,0)$ and $v_t(x,0)$.
- Mollification of a Lipschitz function (no page yet): $F*\rho_\varepsilon$ is smooth, $L$-Lipschitz, within $L\varepsilon$ of $F$, and odd or even with $F$ for an even mollifier.
- [D'Alembert's formula for the wave equation on the line](../../../wave-equation-on-the-line/d-alembert-s-formula.md)
- [Green's second identity](../../../../potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=303), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The two Cauchy problems with the cutoff sinc data on $\mathbb R^3$ are posed as an exercise, with no printed solution, in Chapter 9, Problem 1(a–b), printed p. 293. The main result is derived here.
