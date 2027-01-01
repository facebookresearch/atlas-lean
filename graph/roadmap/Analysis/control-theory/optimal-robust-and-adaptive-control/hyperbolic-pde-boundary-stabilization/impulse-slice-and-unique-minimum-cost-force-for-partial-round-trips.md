# Impulse slice and unique minimum-cost force for partial round trips

Fix a real string of length $L>0$ and speed $c>0$ starting from rest at zero displacement, with $u(0,t)=0$ and normalized force $cu_x(L,t)=g(t)$ in the increasing $x$ direction. Assume $0\le g\le M$ almost everywhere, where $M>0$. Use the energy solution of $u_{tt}=c^2u_{xx}$ and the phase profile $y$ of a target reachable at a finite time $T\ge0$.

Put $\tau=2L/c$. At phase $\theta\in(0,\tau)$ a hit is an integer $k\ge0$ with $\theta+k\tau\lt T$. Let $a=h_+(\theta)$ and $b=h_-(\theta)$ count the even and odd hits respectively. A control reaches this target precisely when

$$
\sum_{k\ge0:\,\theta+k\tau\lt T}(-1)^k g(T-\theta-k\tau)=y(\theta).
$$

All phase formulas hold almost everywhere.

**Impulse interval.** Put $z_-=|y|$ and $z_+=\min(2Ma-y,2Mb+y)$. The possible total impulses $F=\int_0^T g(t)\,dt$ among the controls reaching the target are exactly

$$
\left[\int_0^\tau z_-(\theta)\,d\theta,\ \int_0^\tau z_+(\theta)\,d\theta\right].
$$

**Minimum control cost.** For each such $F$, there is a unique control up to null sets minimizing

$$
J(g)=\int_0^T g(t)^2\,dt
$$

among the controls with this impulse reaching the target. This is the squared cost of the force, not the terminal energy. For real $\lambda$ define

$$
z_\lambda=\begin{cases}
\operatorname{clip}_{[z_-,z_+]}\!\left(\dfrac{(a-b)y+2ab\lambda}{a+b}\right),&b>0,\\
y,&b=0,
\end{cases}
$$

where clipping takes the nearest point of the closed interval. Some $\lambda\in[0,2M]$ satisfies $\int_0^\tau z_\lambda(\theta)\,d\theta=F$. For every such multiplier the same minimizing force is given at the hits by

$$
g_*(T-\theta-k\tau)=\begin{cases}
(z_\lambda+y)/(2a),&k\text{ even},\\
(z_\lambda-y)/(2b),&k\text{ odd}.
\end{cases}
$$

Only the formula for an existing hit is used. If $b=0\lt a$, there is just one even hit. If $a=b=0$, then $y=z_\lambda=0$ and there is no force value to assign. The multiplier need not be unique.

## Depends on

- [Alternating round trips and bounded one-sided string reachability](alternating-round-trips-and-bounded-one-sided-string-reachability.md): the target profile, time traces, hit counts and feasibility condition.
- [Projection onto an interval is a nearest point](../../../numerical-analysis/interval-arithmetic-and-certified-computation/saturating-round-half-up-quantization/abs-sub-proj-icc-le.md)

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Expansion

- Find the possible sums of the two parity totals when their difference is prescribed.
- Separate the cost of distributing a fixed total from the choice of that total under the impulse constraint.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, file dated 28 January 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46 (not read; unverified), for the traveling variables $u_t\pm cu_x$ behind the profile.
- The impulse interval and the minimum-cost control are derived here.
