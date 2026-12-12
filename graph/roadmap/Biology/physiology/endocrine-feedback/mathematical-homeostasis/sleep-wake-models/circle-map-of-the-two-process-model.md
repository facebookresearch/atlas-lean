# Circle map of the two-process model

For functions $T_d,T_u:\mathbb R\to\mathbb R$, the *sleep map* is $T_s=T_u\circ T_d$ (see [Sleep Map](sleep-map.md)): the next sleep onset follows the down map and then the up map. The *circle map* of $T_d$ and $T_u$ is the sleep map modulo one, that is, the map

$$t_0\mapsto T_s(t_0)\bmod 1=T_s(t_0)-\lfloor T_s(t_0)\rfloor,\qquad t_0\in[0,1),$$

of $[0,1)$, identified with the circle $\mathbb R/\mathbb Z$, into itself. The circle map of the two-process model is this map for the down and up maps $T_d,T_u$ of the [two-process model of sleep regulation](two-process-circle-map.md).

## Related topics

The down and up maps of the model are defined from the [thresholds](threshold.md), the [sleep pressure](sleep-pressure.md) and the [wake pressure](wake-pressure.md), with their parameter constraints, on the page on the [down and up maps](two-process-circle-map.md). A periodic orbit of the sleep map with $p$ sleeps in $q$ days is on the page [Is Periodic Orbit](is-periodic-orbit.md).

## Sources

- M. P. BAILEY, G. DERKS and A. C. SKELDON, "Circle maps with gaps: Understanding the dynamics of the two-process model for sleep–wake regulation", *European Journal of Applied Mathematics* 29(5) (2018) 845–868, <https://doi.org/10.1017/s0956792518000190>; open-access published version: Section 2.1, Eqs. (2.1)–(2.5), and Figure 2 (the maps $T_i \bmod 1$).
