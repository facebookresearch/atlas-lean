# Pachepsky–Lutscher–Nisbet–Lewis drift paradox critical river length theorem

This node covers the mathematical resolution of the river *drift paradox* by D. C. Speirs and W. S. C. Gurney (2001) and E. Pachepsky, F. Lutscher, R. M. Nisbet, and M. A. Lewis (2005). Consider a population in a unidirectional advective stream of length $L > 0$ with diffusion $D > 0$, downstream advection speed $v > 0$, intrinsic growth rate $r > 0$, carrying capacity $K > 0$ (the logistic saturation density), no-flux upstream boundary ($D u_x - v u = 0$ at $x = 0$), and hostile downstream boundary ($u(L) = 0$):

$$
\partial_t u = D\,\partial_{xx} u - v\,\partial_x u + r\, u\!\left(1 - \frac{u}{K}\right), \qquad x \in (0, L).
$$

Using the Liouville transformation $w(x) = e^{-vx/(2D)} u(x)$ to convert the linearized operator to self-adjoint Sturm–Liouville form, persistence occurs if and only if:

1. The downstream drift speed satisfies $v < v_c = 2\sqrt{rD}$ (if $v \ge 2\sqrt{rD}$, the population washes out for every finite river length $L$).
2. For $v < 2\sqrt{rD}$, the river length $L$ exceeds the exact critical persistence length

    $$
    L_c = \frac{2 D}{\sqrt{4 r D - v^2}}\,\left(\pi - \arctan\!\left(\frac{\sqrt{4 r D - v^2}}{v}\right)\right)
    $$

    (extending to benthic–drift two-compartment river models with exact net-reproductive-number and upstream-invasion thresholds).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Sturm–Liouville Liouville-transform reduction of the advection–diffusion–logistic operator with Danckwerts upstream and Dirichlet downstream boundary conditions.
2. Exact transcendental characteristic equation for the principal eigenvalue, yielding the critical advection speed $v_c = 2\sqrt{rD}$ and critical river length $L_c$.
3. Extension to the Pachepsky–Lutscher–Nisbet–Lewis benthic–drift coupled system and computation of the critical persistence domain size and upstream spreading speed.

## Sources

- D. C. Speirs and W. S. C. Gurney, "Population persistence in rivers and estuaries", *Ecology* 82 (2001), 1219–1237.
- E. Pachepsky, F. Lutscher, R. M. Nisbet, and M. A. Lewis, "Persistence, spread and the drift paradox", *Theoretical Population Biology* 67 (2005), 61–73.
