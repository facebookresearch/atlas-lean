# Steering a string with bounded nonnegative endpoint force

On $0<x<L$ let a real string of speed $c>0$ start from zero displacement and velocity. Fix its left end, $u(0,t)=0$, and prescribe the normalized right-end force $cu_x(L,t)=g(t)$ in the increasing $x$ direction, with known cap $0\le g\le M$, $M>0$. The interior equation is $u_{tt}=c^2u_{xx}$. Controls are measurable, identified up to null sets; the boundary condition is interpreted using characteristic time traces for energy solutions, the limits in the energy norm of the classical solutions for smooth controls vanishing near $t=0$. The target at time $T$ is $U\in H^1(0,L)$ with $U(0)=0$, and $V\in L^2(0,L)$. There is no separate pointwise terminal condition on $V$ or $U'$.

Put $\tau=2L/c$ and encode the target by a time-phase profile on $(0,\tau)$:

$$y(\theta)=\begin{cases}\tfrac12(V+cU')(L-c\theta),&0<\theta<L/c,\\[2pt]-\tfrac12(V-cU')(c\theta-L),&L/c<\theta<\tau.\end{cases}$$

At phase $\theta$ count the integers $k\ge0$ for which $\theta+k\tau<T$. Denote the counts of **even** and **odd** such indices by $h_+(\theta)$ and $h_-(\theta)$. The terminal target is reachable at $T$ precisely when

$$-M h_-(\theta)\le y(\theta)\le M h_+(\theta)\quad\text{almost everywhere}.$$

In particular the least horizon for the target, without a prescribed impulse, is the essential supremum on $(0,\tau)$ of the following function:

$$t_*(\theta)=\begin{cases}\theta+2(\lceil y(\theta)/M\rceil-1)\tau,&y(\theta)>0,\\ \theta+(2\lceil -y(\theta)/M\rceil-1)\tau,&y(\theta)<0,\\0,&y(\theta)=0.\end{cases}$$

If finite, the least time itself works, including time zero for the zero state. An infinite value means no finite horizon suffices. Thus a finite-energy target need not be attainable with a bounded force.

**Full impulse interval.** At any feasible finite horizon define $z_-=|y|$ and $z_+=\min(2Mh_+-y,\,2Mh_-+y)$. The possible total impulses $F=\int_0^T g(t)\,dt$ in the force normalization above form exactly the closed interval

$$\left[\int_0^\tau z_-(\theta)\,d\theta,\ \int_0^\tau z_+(\theta)\,d\theta\right].$$

For each such $F$ a unique control $g_*$ minimizes $J(g)=\int_0^T g(t)^2dt$, also for a partial round trip, when some phases see no odd hit or no hit at all. For real $\lambda$, on the phases with $h_-(\theta)>0$ put

$$z_\lambda=\operatorname{clip}_{[z_-,z_+]}\!\left(\frac{(h_+-h_-)y+2h_+h_-\lambda}{h_++h_-}\right),$$

where clipping means taking the nearest point of the closed interval, and put $z_\lambda=y$ on the other phases. Some $\lambda\in[0,2M]$ gives $\int_0^\tau z_\lambda\,d\theta=F$. For any such $\lambda$ and almost every phase $\theta$, the value $g_*(T-\theta-k\tau)$ at a hit $k$ is $(z_\lambda+y)/(2h_+)$ for even $k$ and $(z_\lambda-y)/(2h_-)$ for odd $k$, all evaluated at $\theta$. Here $J$ is the squared cost of the **control**, not the energy stored in the final state.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](../../../partial-differential-equations/wave-equation-on-the-line/classical-solution-of-the-wave-equation-on-the-line.md)

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md)

## Expansion

A good expansion splits this node into separate pages for the reachability criterion, the least horizon, the impulse interval and the least-cost control, and links:

- a page stating existence and uniqueness of energy solutions of this string problem (fixed left end, $L^2$ force at the right end, zero initial state), with the terminal state in $H^1(0,L)\times L^2(0,L)$ depending continuously on the control;
- a page stating the characteristic representation of these solutions, $y(\theta)=\sum_{k\ge0:\,\theta+k\tau<T}(-1)^kg(T-\theta-k\tau)$ for the profile of the state at time $T$ (Ivrii, §2.6.3, printed p. 78, and §2.6.5, printed p. 82, give the continuation on an interval and the homogeneous end reflections);
- a page stating that the energy $\tfrac12\int_0^L(V^2+c^2|U'|^2)\,dx$ of a state equals $c\int_0^\tau y^2\,d\theta$ for its profile $y$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, file dated 28 January 2026, read 11 December 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46, for the traveling variables $u_t\pm cu_x$ behind the profile $y$. The main result is derived here.
