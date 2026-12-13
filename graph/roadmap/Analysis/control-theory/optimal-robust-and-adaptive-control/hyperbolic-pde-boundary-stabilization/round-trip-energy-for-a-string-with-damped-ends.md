# Round-trip energy and sharp extinction times for a string with two damped ends

Let $L,c>0$ and $a,b\ge0$. A real string on $0<x<L$ satisfies $u_{tt}=c^2u_{xx}$, with the increasing-coordinate derivative at both ends and the passive boundary laws

$$
 cu_x(0,t)=a u_t(0,t),\qquad cu_x(L,t)=-b u_t(L,t).
$$

Write $X(t)=(u_t(\cdot,t),cu_x(\cdot,t))$ for the energy state and $E(t)=\|X(t)\|_{L^2(0,L)^2}^2/2$. Constant displacements have zero energy. Let $\tau=L/c$, $r_a=(1-a)/(1+a)$ and $r_b=(1-b)/(1+b)$. For every finite-energy initial state and every $t\ge0$,

$$
 X(t+2\tau)=r_a r_b X(t),\qquad E(t+2\tau)=(r_a r_b)^2 E(t).
$$

The least time after which **every** initial state has zero energy is $\tau$ if $a=b=1$, and $2\tau$ if exactly one of $a,b$ is one. If neither is one, no nonzero energy state becomes zero in finite time. Extinction refers to velocity and strain: the final displacement can be a nonzero constant.

## Depends on

- [Linear diagonal hyperbolic system and boundary dissipativity invariants ρ₁ and ρ∞](linear-hyperbolic-system-boundary-coupling-matrix.md): a boundary feedback prescribes characteristics entering the interval from those leaving it. Here the two transport speeds have the same magnitude $c$, and each endpoint reflects only its own incident wave. For rough data the boundary laws refer to the characteristic evolution described below, not pointwise traces of arbitrary $L^2$ functions.

## Proof depends on

- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md): set $R=u_t-cu_x$ and $S=u_t+cu_x$. Differentiation gives $R_t+cR_x=0$ and $S_t-cS_x=0$. They travel to the right and left, respectively. Solving the left boundary law gives $R(0,t)=r_a S(0,t)$; the right law gives $S(L,t)=r_b R(L,t)$. In classical variables the flux identity $E'(t)=c^2[u_tu_x]_{0}^{L}=-c(a|u_t(0,t)|^2+b|u_t(L,t)|^2)$ verifies the passive signs.
- [D'Alembert's formula for the wave equation on the line](../../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md): between reflections the transport equations translate the profiles without changing amplitude. Unfold the two copies of the interval into a circle of length $2L$: use coordinate $y=x$ for $R$ and $y=2L-x$ for $S$. Both profiles move in the direction of increasing $y$ with speed $c$, and a crossing of $L$ or $0$ multiplies the amplitude by $r_b$ or $r_a$, respectively. This rule composes in time and is an $L^2$ contraction: it is translation on the circle followed by multiplication by a piecewise constant weight of modulus at most one. It therefore extends the dynamics from smooth profiles vanishing near the endpoints, which are dense in the two $L^2$ components, to all finite-energy states. The change of variables is invertible, $u_t=(R+S)/2$, $cu_x=(S-R)/2$, and $E=\tfrac14\int_0^L(R^2+S^2)\,dx$. Each full turn crosses both endpoints exactly once, apart from immaterial choices at individual crossing points. After $2\tau$ the translated coordinate is the original one and its multiplier is $r_a r_b$, proving both identities. No division by a reflection coefficient is used. For the extinction claim, the boundary crossings at which the multiplier is zero are precisely the matched ends (coefficient one). With two matches the distance between consecutive absorbing crossings on the unfolded circle is $L$; with one match it is $2L$. Write $D$ for this distance. Every characteristic meets an absorbing crossing by time $D/c$, proving the uniform upper bound. For each $0\le s<D/c$, place a nonzero smooth packet strictly after one absorbing crossing and at distance less than $D-cs$ from it, supported away from the endpoints. Its entire support travels for time $s$ without reaching the next absorbing crossing. Any reflection it does experience has nonzero multiplier, so its energy at $s$ is positive. The packet represents admissible data: choose the initial velocity from $(R+S)/2$ and integrate $(S-R)/(2c)$ for the initial displacement. Thus neither claimed time can be decreased. Without a match every finite path has only finitely many factors, all nonzero; translation preserves sets of positive measure, so a nonzero input cannot disappear.

## Related topics

- [Strict exponential L² Lyapunov function for linear 1D hyperbolic systems](strict-exponential-l2-lyapunov-function-for-linear-hyperbolic-systems.md): gives exponential decay under a general dissipativity condition; it does not measure the least extinction time for matched ends.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=94), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46, for the two characteristic variables and traveling profiles; §9.2.1, (9.2.2), printed p. 289, for the local wave energy law. Solving the half-line problem with a velocity-dependent endpoint law and discussing the reflected wave for the specified incident data is posed as an exercise in Problem 5(a)–(b), printed p. 84 (§2.6). The two-end round-trip factor and the least uniform energy-extinction times are deductions here, not conclusions of that exercise.
