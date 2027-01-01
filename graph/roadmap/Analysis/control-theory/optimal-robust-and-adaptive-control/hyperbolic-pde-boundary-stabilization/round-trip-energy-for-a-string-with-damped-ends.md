# Round-trip energy and sharp extinction times for a string with two damped ends

Let $L,c>0$ and $a,b\ge0$. A real string on $0<x<L$ satisfies $u_{tt}=c^2u_{xx}$, with the increasing-coordinate derivative at both ends and the passive boundary laws

$$
 cu_x(0,t)=a u_t(0,t),\qquad cu_x(L,t)=-b u_t(L,t).
$$

Write $X(t)=(u_t(\cdot,t),cu_x(\cdot,t))$ for the energy state and $E(t)=\|X(t)\|_{L^2(0,L)^2}^2/2$. Constant displacements have zero energy. Let $\tau=L/c$, $r_a=(1-a)/(1+a)$ and $r_b=(1-b)/(1+b)$, and use the characteristic variables $R=u_t-cu_x$ and $S=u_t+cu_x$, so that $u_t=(R+S)/2$ and $cu_x=(S-R)/2$. For a classical solution ($u$ twice continuously differentiable on $[0,L]\times[0,\infty)$), $R_t+cR_x=0$ and $S_t-cS_x=0$, and the boundary laws read $R(0,t)=r_aS(0,t)$ and $S(L,t)=r_bR(L,t)$. For any finite-energy initial state $X(0)\in L^2(0,L)^2$, these rules define $X(t)$ for $t\ge0$ along characteristics: for almost every $x$, the value of $R$ or $S$ at $(x,t)$ is the value of $R$ or $S$ at time $0$ at the point where the backward characteristic through $(x,t)$ reaches $t=0$, times $r_a$ for each reflection of that characteristic at $x=0$ and $r_b$ for each reflection at $x=L$. Going back in time, this characteristic moves with speed $c$, to the left while it carries $R$ and to the right while it carries $S$, and it switches between $R$ and $S$ at each end it meets. For a classical solution this gives back its own energy state. For every finite-energy initial state and every $t\ge0$,

$$
 X(t+2\tau)=r_a r_b X(t),\qquad E(t+2\tau)=(r_a r_b)^2 E(t).
$$

The least time after which **every** finite-energy initial state has zero energy is $\tau$ if $a=b=1$, and $2\tau$ if exactly one of $a,b$ is one. If neither is one, no nonzero energy state becomes zero in finite time. Extinction (zero energy) refers to velocity and strain: for a classical solution the final displacement can be a nonzero constant.

## Depends on

- [Linear diagonal hyperbolic system and boundary dissipativity invariants ρ₁ and ρ∞](linear-hyperbolic-system-boundary-coupling-matrix.md)

## Proof depends on

- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md)
- [D'Alembert's formula for the wave equation on the line](../../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md)

## Related topics

- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md): gives exponential decay under a general dissipativity condition; it does not give the least extinction time when $a=1$ or $b=1$.

## Expansion

A good expansion links:

- The wave equation on a bounded interval with velocity-dependent endpoint laws $cu_x=\pm a u_t$: its classical solutions and its finite-energy states (no page yet; a half-line endpoint law of this kind is in Ivrii, Problems to §2.6, Problem 5, printed p. 84).
- Transport of the characteristic variables $u_t\mp cu_x$ along the two families of characteristics (no page yet; Ivrii, §2.3.2, (2.3.2)–(2.3.7), printed p. 46), and [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md).
- Reflection of a characteristic variable at a passive end, with reflection coefficient $(1-a)/(1+a)$ (no page yet).
- The unfolding of the pair $(R,S)$ on $(0,L)$ into one $2L$-periodic function on the line, under which the evolution is a translation times a reflection weight (no page yet).
- The energy of the wave equation: [Wave Energy](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md) (Ivrii, §9.2.1, (9.2.2), printed p. 289).
- [D'Alembert's formula for the wave equation on the line](../../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md), for the example whose final displacement is a nonzero constant.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=94), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46, for the characteristic variables $u_t\pm cu_x$ of the wave equation; §9.2.1, (9.2.2), printed p. 289, for the energy density of the wave equation (in its local energy law); Problems to §2.6, Problem 5(a)–(b), printed p. 84, for a velocity-dependent endpoint law of the kind used here, on a half-line. The main result is derived here.
