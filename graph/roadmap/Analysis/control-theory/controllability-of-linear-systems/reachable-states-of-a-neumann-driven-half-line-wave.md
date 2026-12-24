# Reachable states and the cost of a permanent displacement for a half-line wave

Let $c,T>0$. Start the real wave equation $u_{tt}=c^2u_{xx}$ on $x>0$ from zero displacement and velocity. Drive it by the increasing-coordinate endpoint derivative $u_x(0,t)=q(t)$, with real $q\in L^2(0,T)$ extended by zero outside that interval. Use the energy solution obtained by completing smooth boundary inputs: for smooth $q$ with compact support in $(0,T)$ the problem has exactly one solution $u$ with continuous partial derivatives up to order two on $[0,\infty)\times[0,\infty)$, and for each $t\ge0$ the map $q\mapsto(u(\cdot,t),u_t(\cdot,t))$ extends by continuity from these $q$ to all of $L^2(0,T)$, with values in $H^1(0,\infty)\times L^2(0,\infty)$, where $H^1=W^{1,2}$; for $q\in L^2(0,T)$, $(u(\cdot,t),u_t(\cdot,t))$ denotes the extended map's value and $u_x(\cdot,t)$ the weak derivative of $u(\cdot,t)$. Its states $(U,V)=(u(\cdot,T),u_t(\cdot,T))$ are exactly the pairs satisfying

$$
U\in H^1(0,\infty),\quad U=0\ \text{a.e. on }(cT,\infty),\qquad V=-cU',
$$

where $U'$ is the weak derivative of $U$. Every reachable pair has exactly one control up to equality almost everywhere: $q(s)=U'(c(T-s))$ for $0<s<T$. Its wave energy at and after time $T$ is $E=c^3\int_0^T q^2\,ds$, using $E=\tfrac12\int_0^\infty (u_t^2+c^2u_x^2)\,dx$. After the pulse, the displacement is constant on $0<x<c(t-T)$ with value $D=-c\int_0^T q(s)\,ds$. For a prescribed $D$, the least possible wave energy is $cD^2/T$, attained exactly by $q=-D/(cT)$ almost everywhere on $(0,T)$. This is a statement about energy, not the squared $L^2$ norm of the displacement: if $D\ne0$, the latter grows linearly after switch-off.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Wave Energy](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

A good expansion links:

- A page stating that, for $q$ smooth with compact support in $(0,T)$, the half-line problem has the unique classical solution $u(x,t)=-c\int_0^{t-x/c}q(s)\,ds$.
- A page stating that, for a classical solution with zero initial data and $u_x(0,t)=0$, the energy $\tfrac12\int_0^{X-ct}(u_t^2+c^2u_x^2)\,dx$ is nonincreasing in $t$.
- A page stating that a function in $W^{1,2}$ of an interval has an absolutely continuous representative whose increments are the integrals of its weak derivative.
- A page stating that a bounded linear map defined on a dense subspace of a normed space, with values in a Banach space, has exactly one continuous extension.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=79), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.2(a), (2.6.13)–(2.6.16), printed p. 69, for the setting: the wave equation $u_{tt}=c^2u_{xx}$ on $x>0$ with zero initial displacement and velocity and the boundary condition $u_x(0,t)=q(t)$. The main result is derived here.
