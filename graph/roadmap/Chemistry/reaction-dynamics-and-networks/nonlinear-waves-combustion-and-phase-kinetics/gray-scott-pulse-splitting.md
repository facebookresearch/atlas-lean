# Doelman–Kaper–Zegeling Gray–Scott Pulse Existence and Splitting

In a singular scaling of the one-dimensional Gray–Scott model, geometric singular perturbation theory proves existence of localized single-pulse and spatially periodic multi-pulse steady states, and the source's asymptotic arguments and numerics indicate that their existence boundary organizes pulse self-replication.

Consider the Gray–Scott model on $\mathbb{R}$,

$$
U_t = U_{xx} + A(1-U) - UV^2, \qquad V_t = \delta^2 V_{xx} - BV + UV^2,
$$

with $0<\delta\ll1$ and the scaling $A = \delta^2 a$, $B = \delta^{2\alpha} b$ for fixed constants $a>0$, $b>0$ and a fixed exponent $\alpha$ in the range treated in the source. Stationary solutions satisfy a four-dimensional reversible system of ODEs in $x$ with a slow variable $U$ and a fast variable $V$; the fast subsystem, for frozen $U$, has the homoclinic solution of $V'' = bV - UV^2$ (after rescaling), and the slow manifold $\{V=0\}$ is normally hyperbolic.

(i) Single pulses. For $(a,b)$ in an explicit open parameter region and all sufficiently small $\delta>0$, there is a stationary solution homoclinic to the trivial state $(U,V) = (1,0)$: its $V$-component is concentrated on an interval of width $O(\delta/\sqrt{B})=O(\delta^{1-\alpha})$ around the pulse center and is exponentially small outside it, while $U$ varies on the slow length scale $O(A^{-1/2})=O(\delta^{-1})$ and has a dip at the center.

(ii) Periodic multi-pulse patterns. For $(a,b)$ in an explicit region and each spatial period in an explicit range, there are stationary spatially periodic solutions consisting of one fast $V$-pulse per period separated by slow $U$-segments, and their existence region is bounded by an explicit curve at which pulse solutions cease to exist through a saddle-node.

(iii) Splitting mechanism (formal and numerical, not part of the theorem). The source's asymptotic arguments and simulations indicate that self-replicating pulses in the time-dependent problem appear for parameters beyond the existence boundary of (ii), which therefore organizes the pulse-splitting regime.

## Context

The Gray–Scott model of cubic autocatalysis in an open reactor produces the striking self-replicating spots observed in experiments on chemical media. This analysis is the first rigorous construction of its localized patterns and explains why replication begins where stationary pulses stop existing.

## Depends on

None.

## Proof depends on

None.

## Expansion

After rescaling $U$ and $V$ by powers of $\delta$ adapted to $\alpha$, the stationary problem becomes a slow–fast system with a two-dimensional normally hyperbolic slow manifold; Fenichel theory gives persistence of this manifold and of its stable and unstable manifolds for small $\delta$. Pulse solutions are orbits that leave the slow manifold along the fast homoclinic of the frozen-$U$ subsystem and return; a Melnikov-type computation of the change in the slow variable during a fast excursion yields matching conditions, and transversality of their solutions gives existence for small $\delta$. Periodic patterns are obtained by matching repeated fast jumps to slow segments, and the saddle-node is where the matching equation loses its solutions. The splitting statement (iii) is supported by the source's asymptotic arguments and numerical simulation rather than proved in full. Prerequisites are Fenichel's persistence theorems, the exchange lemma or an equivalent tracking estimate near the slow manifold, the explicit fast homoclinic and its Melnikov integral, and reversibility arguments to close symmetric orbits.

## Sources

- [A. Doelman, T. J. Kaper and P. A. Zegeling, Pattern formation in the one-dimensional Gray–Scott model, Nonlinearity 10 (1997) 523–563](https://doi.org/10.1088/0951-7715/10/2/013)
