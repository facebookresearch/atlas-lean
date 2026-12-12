# Three-dimensional waves from a sinc profile cut off at its first zero

On $\mathbb R^3$ with unit wave speed, let $h(r)=\sin(r)/r$ for $0<r<\pi$, $h(0)=1$, and $h(r)=0$ for $r\ge\pi$. Define the odd function $H(s)=\sin(s)$ on $|s|<\pi$ and zero elsewhere, and its even primitive $P(s)=1-\cos(\min(|s|,\pi))$. For $r=|x|>0$ and every real $t$, radial solutions of $u_{tt}=\Delta u$ with initial data $(u,u_t)=(h,0)$ and $(0,h)$, respectively, are

$$u_D(r,t)=\frac{H(r+t)+H(r-t)}{2r},\qquad u_V(r,t)=\frac{P(r+t)-P(r-t)}{2r}.$$

These are distributional solutions across the fronts from the cutoff; no classical regularity there is asserted. Both vanish when $|r-|t||>\pi$. At fixed $t$ the radial limit as $r\downarrow0$ is $H(t)$ for $u_V$, and for $u_D$ it is $\cos t$ if $|t|<\pi$, zero if $|t|>\pi$, and $-1/2$ if $|t|=\pi$. The last value is a spatial limit at fixed time, not a joint continuity claim.

## Depends on

- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md): the radius is the Euclidean distance from the origin.
- [Test function on an open set](../../../weak-solutions-of-elliptic-equations/is-test-function-on.md): the wave equation in the distributional sense is tested against smooth compactly supported space-time functions.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../../wave-equation-on-the-line/d-alembert-s-formula.md): for a smooth radial wave $U$, the signed-radius unknown $w=rU$ continued oddly solves $w_{tt}=w_{rr}$, since $(rU)_{rr}=r(U_{rr}+2U_r/r)$. The compact datum corresponds to $rh(r)=H(r)$ for $r>0$. For smooth odd approximations to $H$, the line formula averages the two translates for displacement, and integrates between $r-t$ and $r+t$ for velocity. Oddness gives smooth radial quotients at zero for these smooth data (a smooth odd function divided by its argument extends as a smooth even function). In the limit the integral for the second formula is evaluated by $P^\prime=H$. Outside the stated shell the two $H$ values are zero and both $P$ values equal $2$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): to justify the cutoff, convolve $H$ on the line with even nonnegative smooth mollifiers of unit mass supported in $[-\varepsilon,\varepsilon]$. It is Lipschitz, so these odd approximations converge uniformly and retain a common Lipschitz bound and sup norm. The displacement numerator is a difference of translates $H(t+r)-H(t-r)$; the velocity numerator is a difference of the even primitive at the same two arguments. The quotients for the smooth approximations are therefore locally uniformly bounded even near $r=0$. They converge for $r>0$, and their radial initial data converge there to $h$ with the same bounds. Passing to the limit in the integrated wave equation against a test on $t\ge0$ gives both initial traces: the boundary terms use the initial displacement and velocity, not derivatives of the cutoff. Time reflection gives the corresponding negative-time solution. Finally the center limits are the symmetric derivative of $H$ and the ordinary derivative of $P$ at $t$. At either cutoff point the two one-sided slopes of $H$ are $-1$ and $0$, yielding their average.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=303), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The Cauchy problems with cutoff sinc data are posed as an exercise in Chapter 9, Problem 1(a–b), printed p. 293, including the signed-radius reduction hint.
