# Benichou-Coppey-Moreau-Suet-Voituriez theorem: intermittent search with optimally tuned phase durations minimizes the mean target-finding time

A searcher that alternates slow diffusive phases, in which it can detect targets, with fast ballistic phases, in which it cannot, finds hidden targets fastest for specific optimal mean durations of the two phases.

Let a searcher on a circle of length $L$ (equivalently a line with targets spaced by $L$) alternate phase 1, diffusion with coefficient $D>0$ during which it finds the target on reaching it, and phase 2, ballistic motion at speed $V>0$ in a random direction without detection, with exponentially distributed durations of means $\tau_1,\tau_2>0$. Let $\bar t(\tau_1,\tau_2)$ be the mean first passage time to the target averaged over a uniformly distributed starting point.

**Theorem (Benichou, Coppey, Moreau, Suet and Voituriez, 2005).** Under the hypotheses above, $\bar t$ has an exact closed-form expression, and when targets are sparse ($L$ large compared with $D/V$) it attains a global minimum over $(0,\infty)^2$ at explicit optimal durations $(\tau_1^{*},\tau_2^{*})$, with $\bar t(\tau_1^*,\tau_2^*)$ much smaller than the purely diffusive mean search time $L^2/(12D)$:

$$
\bar t(\tau_1^{*},\tau_2^{*})=\min_{\tau_1,\tau_2>0}\bar t(\tau_1,\tau_2)\ \ll\ \frac{L^{2}}{12D}\qquad\text{for}\ \frac{LV}{D}\gg1 .
$$

The purely diffusive value $L^2/(12D)$ is the mean exit time of Brownian motion from an interval of length $L$ averaged over a uniform start; intermittency beats it because ballistic relocation decorrelates successive diffusive explorations.

## Depends on

None.

## Proof depends on

- [Survival probability and Laplace transform of one-dimensional Brownian motion](../../../../Probability/stochastic-processes/stochastic-resetting-and-active-particles/brownian-resetting-capstone/brownian-half-line-survival-laplace-transform.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-state intermittent search model and its renewal structure.
2. Backward equations for mean first passage times; survival of the diffusive phase on an interval.
3. Exact solution in one dimension and asymptotics for sparse targets.
4. Optimal phase durations and comparison with pure diffusion.

## Sources

- [O. Benichou, M. Coppey, M. Moreau, P.-H. Suet and R. Voituriez, *Optimal search strategies for hidden targets*, Physical Review Letters 94 (2005), 198101.](https://doi.org/10.1103/PhysRevLett.94.198101)
