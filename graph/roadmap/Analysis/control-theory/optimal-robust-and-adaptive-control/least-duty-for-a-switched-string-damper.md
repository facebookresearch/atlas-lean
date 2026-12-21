# Least duty for a switched string damper

A string satisfies $u_{tt}=c^2u_{xx}$ for $0<x<L$, with $c,L>0$ and $u(0,t)=0$. Its right endpoint can switch between lossless reflection and damping. Choose a measurable active set $G$ on the unit phase circle $\mathbb T=\mathbb R/\mathbb Z$, with duty $|G|$ (normalized length), clock period $P>0$, and active reflection amplitude $0\le r<1$. Impose, in the increasing $x$ coordinate,

$$cu_x(L,t)=-b(t)u_t(L,t),\qquad b(t)=\frac{1-r}{1+r}\mathbf1_G(t/P\bmod 1).$$

Sets differing on a null set represent the same gate. Write $\tau=2L/c$ for one round trip and $\alpha=\tau/P\bmod1$. Fix integers $n\ge1$, $0\le\ell\le n$. The design requirement is at least $\ell$ active right-end encounters in $n$ consecutive round trips for almost every ray, **uniformly over start times**. Gates can be disconnected; a single interval is not required.

- If $\alpha=p/q$ in lowest terms (including $\alpha=0$, $q=1$), the **least** duty is $\lceil q\ell/n\rceil/q$. A union of arcs attains it even when $n>q$.
- If $\alpha$ is irrational, the **infimum** is $\ell/n$. For $0<\ell<n$ it is not attained by any measurable gate, but gates consisting of finitely many arcs attain the requirement at duties arbitrarily close to it. If at most $M$ arcs are allowed for a fixed positive integer $M$, the minimum exists and is strictly greater than $\ell/n$ in this case. The endpoint duties zero and one are attained for $\ell=0$ and $\ell=n$, respectively.

For $0<r<1$ the design requirement is exactly that the worst ratio of final to initial **energy** over duration $n\tau$ be at most $r^{2\ell}$. For $r=0$ the choice $\ell=1$ gives the least duty or infimum for extinction by that deadline. In particular a budget equal to a nonattained irrational infimum does not suffice. The time horizon here is fixed in advance; no limiting decay exponent is involved.

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](hyperbolic-pde-boundary-stabilization/one-dimensional-quasilinear-hyperbolic-balance-law.md): The energy norm squared is $\int_0^L(|g|^2+c^2|f'|^2)dx$ for initial displacement $f\in H^1(0,L)$ with $f(0)=0$ and velocity $g\in L^2(0,L)$. The physical energy differs by a common factor of one half, which cancels from ratios. A measurable switching law is understood by characteristic transport with the incoming trace prescribed by the reflected outgoing trace at almost every boundary time.

## Proof depends on

- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](hyperbolic-pde-boundary-stabilization/riemann-invariants-and-characteristic-coordinates.md)
- [D'Alembert's formula for the wave equation on the line](../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md)

## Expansion

A good expansion links pages for:

- The uniform energy ratio in terms of visits of a circle rotation.
- Balanced cyclic windows that attain the rational duty bound.
- Near-grid approximation of the infimum for an irrational rotation.
- Compactness in $L^1$ of gates with at most $M$ arcs.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46, for the two traveling characteristic variables, and §9.2.1, (9.2.2), printed p. 289, for the local energy law. Solving the half-line wave problem with a velocity-dependent boundary condition and discussing the reflected wave for the stated incident data is posed as an exercise in Problem 5(a)–(b) of Problems to §2.6, printed p. 84. The main result is derived here.
