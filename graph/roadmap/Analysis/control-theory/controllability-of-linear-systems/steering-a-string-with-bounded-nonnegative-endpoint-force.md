# Steering a string with bounded nonnegative endpoint force

On $0<x<L$ let a real string of speed $c>0$ start from zero displacement and velocity. Fix its left end, $u(0,t)=0$, and prescribe the normalized right-end force $cu_x(L,t)=g(t)$ in the increasing $x$ direction, with known cap $0\le g\le M$, $M>0$. The interior equation is $u_{tt}=c^2u_{xx}$. Controls are measurable, identified up to null sets; the boundary condition is interpreted using characteristic time traces for energy solutions. The target at time $T$ is $U\in H^1(0,L)$ with $U(0)=0$, and $V\in L^2(0,L)$. There is no separate pointwise terminal condition on $V$ or $U'$.

Put $\tau=2L/c$ and encode the target by a time-phase profile on $(0,\tau)$:

$$y(\theta)=\begin{cases}\tfrac12(V+cU')(L-c\theta),&0<\theta<L/c,\\[2pt]-\tfrac12(V-cU')(c\theta-L),&L/c<\theta<\tau.\end{cases}$$

At phase $\theta$ count the integers $k\ge0$ for which $\theta+k\tau<T$. Denote the counts of **even** and **odd** such indices by $h_+(\theta)$ and $h_-(\theta)$. The terminal target is reachable at $T$ precisely when

$$-M h_-(\theta)\le y(\theta)\le M h_+(\theta)\quad\text{almost everywhere}.$$

In particular the least horizon for the target, without a prescribed impulse, is the essential supremum on $(0,\tau)$ of the following function:

$$t_*(\theta)=\begin{cases}\theta+2(\lceil y(\theta)/M\rceil-1)\tau,&y(\theta)>0,\\ \theta+(2\lceil -y(\theta)/M\rceil-1)\tau,&y(\theta)<0,\\0,&y(\theta)=0.\end{cases}$$

If finite, the least time itself works, including time zero for the zero state. An infinite value means no finite horizon suffices. Thus a finite-energy target need not be attainable with a bounded force.

**Full impulse interval.** At any feasible finite horizon define $z_-=|y|$ and $z_+=\min(2Mh_+-y,\,2Mh_-+y)$. The possible total impulses $F=\int_0^T g(t)\,dt$ in the force normalization above form exactly the closed interval

$$\left[\int_0^\tau z_-(\theta)\,d\theta,\ \int_0^\tau z_+(\theta)\,d\theta\right].$$

For each such $F$ a unique control minimizes $J(g)=\int_0^T g(t)^2dt$. The formula below gives it even for a partial round trip, when some phases see no odd hit or no hit at all. This is the squared cost of the **control**, not the energy stored in the final state.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](../../partial-differential-equations/wave-equation-on-the-line/classical-solution-of-the-wave-equation-on-the-line.md): displacement and its time derivative are the Cauchy data of the wave equation. Here the interval starts at rest, and its energy state is determined by $(u_x,u_t)$ because the trace of $u$ at the left end is fixed. We first use smooth controls supported away from the initial time and then extend their terminal-state map in the energy norm.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md): the two traveling parts, scaled to speed $c$, carry $P=u_t+cu_x$ to the left and $Q=u_t-cu_x$ to the right. Indeed $P_t-cP_x=0$ and $Q_t+cQ_x=0$. At the left end $Q=-P$ and at the right $P=Q+2g$. Write $A(t)=P(L,t)$, with $A(t)=0$ for $t<0$. Following a right-end encounter back to the preceding one gives $A(t)=2g(t)-A(t-\tau)$, using the zero initial state for characteristics that reach time zero first. Hence

$$P(x,T)=A(T-(L-x)/c),\qquad Q(x,T)=-A(T-(L+x)/c).$$

Conversely these translated traces, with $T$ replaced by running time $t$, satisfy the transport equations, the endpoint reflection laws and zero initial data. They determine the wave: integrate $u_x=(P-Q)/(2c)$ from the fixed end; the transport equations and $P(0,t)+Q(0,t)=0$ give $u_t=(P+Q)/2$. This also proves uniqueness for smooth data.

Unrolling the delay recurrence at the terminal time now gives the single constraint per phase

$$ y(\theta)=\sum_{k\ge0:\,\theta+k\tau<T} (-1)^k g(T-\theta-k\tau).$$

Apart from the null set of division points, these arguments partition $(0,T)$ without repetition as $\theta$ varies: use the remainder of $T-t$ modulo $\tau$. In particular time integration becomes integration in $d\theta$ of the sum over hits, with no factor of $c$. The terminal wave energy $\tfrac12\int_0^L(V^2+c^2|U'|^2)dx$ equals $c\int_0^\tau y^2d\theta$ by the two characteristic formulas. Since the number of hits is uniformly finite for fixed $T$, Cauchy–Schwarz in the sum bounds this energy by a constant times $\int_0^T g^2$. Thus smooth approximation in $L^2$ gives the energy solution at each time with these same traces. The folded map specifies the terminal energy state exactly, since it recovers both $V+cU'$ and $V-cU'$ and $U(0)=0$. Values at isolated characteristic junctions are immaterial.

**Capacity and time.** In a phase let $P_0$ be the sum of all even-hit controls and $N_0$ the sum of all odd-hit controls. The equation is $P_0-N_0=y$. Their independent ranges are $[0,Mh_+]$ and $[0,Mh_-]$: any allowed sum can be distributed equally among the hits of that parity. Empty groups have sum zero. This proves necessity and sufficiency of the reachability inequalities (take $P_0=\max(y,0)$ and $N_0=\max(-y,0)$ for a measurable construction). If $y>0$ the last even hit required has index $2(\lceil y/M\rceil-1)$; if $y<0$ the last required odd index is $2\lceil-y/M\rceil-1$. Taking the essential supremum of their ages gives the time formula. A smaller time omits a required hit on a set of positive measure. Equality $T=\theta+k\tau$ can omit a hit only for countably many $\theta$ for fixed $T$, so the finite supremum is attained. As an illustration, constant phase targets $y=M$ and $y=-M$ need times $\tau$ and $2\tau$, respectively, although they have the same energy.

**Impulse and cost.** Put $z=P_0+N_0$; then $P_0=(z+y)/2$ and $N_0=(z-y)/2$. The two box constraints are equivalent to $z_-\le z\le z_+$. These endpoints are measurable and bounded for fixed feasible $T$. The impulse is $\int z$; interpolating the two endpoint profiles by a constant mixing fraction gives every intermediate impulse, including the case when the interval is a singleton.

For fixed $z$ in a phase, strict convexity gives the least sum of squared controls by equal distribution among the hits of each parity. If both counts are positive, its value is

$$C_\theta(z)=\frac{(z+y)^2}{4h_+}+\frac{(z-y)^2}{4h_-}.$$

If there are no odd hits there is no choice: $z=y\ge0$ and the even group takes the equal share when nonempty. With no hits, necessarily $y=z=0$ and the cost is zero. This covers in particular horizons shorter than the first round trip.

For a real multiplier $\lambda$, on phases with both counts positive set

$$ z_\lambda=\operatorname{clip}_{[z_-,z_+]}\!\left(\frac{(h_+-h_-)y+2h_+h_-\lambda}{h_++h_-}\right),$$

where clipping means nearest point of the closed interval; use the forced $z$ on all other phases. This minimizes $C_\theta(z)-\lambda z$, since the unclipped value solves $C_\theta'(z)=\lambda$. The derivative on the feasible interval is the sum of the two per-hit shares, so lies in $[0,2M]$. Thus $\lambda=0$ and $\lambda=2M$ select the lower and upper impulse endpoints respectively, including any degenerate intervals. The integral of $z_\lambda$ is continuous and nondecreasing by clipping and bounded convergence. Choose $\lambda$ with $\int_0^\tau z_\lambda=F$. At the time $T-\theta-k\tau$ assign $(z_\lambda+y)/(2h_+)$ for even $k$, or $(z_\lambda-y)/(2h_-)$ for odd $k$, evaluating a quotient only for a hit of that parity. These measurable values define $g_*$ almost everywhere and obey the cap. Integrating the phasewise optimality and canceling $\lambda F$ proves global optimality. The minimum is $\int C_\theta(z_\lambda)d\theta$ with any empty group's zero contribution omitted. A multiplier need not be unique, but strict convexity on the convex feasible set gives a unique minimizing control up to null sets.

For every other control $g$ with the **same** target and impulse, the segment from $g_*$ to $g$ is feasible. The right derivative of its cost at $g_*$ is nonnegative, so $\int g_*(g-g_*)\,dt\ge0$. Expanding the square proves the deficit estimate $J(g)-J(g_*)\ge\|g-g_*\|_{L^2(0,T)}^2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46, for the traveling variables; §2.6.3, (2.6.42)–(2.6.44) and the endpoint continuation argument, printed p. 78, for the forward interval construction; §2.6.5, printed p. 82, for the odd and even homogeneous reflection rules. The one-sided input, alternating capacity test, least horizon, impulse interval and minimum-cost formula are deductions here.
