# Redox threshold model of the Great Oxidation Event

Two primary producers compete for a limiting nutrient: anoxygenic photosynthetic bacteria with density $x_1$, which need ferrous iron, and cyanobacteria with density $x_2$, which split water and release oxygen. The redox threshold is the iron availability at which their per-capita growth rates agree.

**Setting.** The [parameters](params.md) are the reproductive rates $r_1, r_2 > 0$, the competition coefficient $c > 0$, the immigration rates $u_1, u_2 \ge 0$ from refuge niches, the oxygen production rate $a > 0$, the oxygen removal rate $b > 0$ and the iron-depletion coefficient $\alpha > 0$. With total density $x = x_1 + x_2$ and iron availability $z_1$, a pair $(x_1, x_2)$ [solves the competition dynamics](is-solution.md) if for every $t \ge 0$

$$\dot x_1 = x_1(r_1 z_1 - c x) + u_1, \qquad \dot x_2 = x_2(r_2 - c x) + u_2 .$$

The [redox threshold](threshold.md) is the iron availability $z_1^* = r_2/r_1$. The [steady-state oxygen](oxygen.md) at cyanobacterial density $x_2$ is $z_2 = a x_2/b$, the steady state of $\dot z_2 = a x_2 - b z_2$, and the [steady-state iron availability](iron.md) at oxygen level $z_2$ is $z_1 = 1/(1 + \alpha z_2)$.

**Theorem.** Assume $r_2 < r_1$. Then:

1. $r_1 z_1^* = r_2$.
2. For a solution without immigration ($u_1 = u_2 = 0$), at every time $t \ge 0$ at which $x_1, x_2 > 0$, the function $\ln(x_1/x_2)$ is differentiable with derivative $r_1 z_1 - r_2$.
3. For a solution without immigration and $0 \le s$, if $x_1, x_2 > 0$ on $[s, t]$, then $x_1/x_2$ is strictly increasing on $[s, t]$ if $z_1 > z_1^*$ throughout $[s, t]$, and strictly decreasing on $[s, t]$ if $z_1 < z_1^*$ throughout $[s, t]$.
4. For every real $x_2$, $a x_2 - b z_2 = 0$ for the steady-state oxygen $z_2 = a x_2 / b$.
5. For $z_2 \ge 0$, the steady-state iron availability $1/(1 + \alpha z_2)$ is below $z_1^*$ if and only if $z_2 > (r_1 - r_2)/(\alpha r_2)$.
6. For $x_2 \ge 0$, the steady-state iron availability at the steady-state oxygen of $x_2$ is below $z_1^*$ if and only if $x_2 > b\,(r_1 - r_2)/(a\,\alpha\,r_2)$.

## Sources

- A. H. Knoll and M. A. Nowak, "The timetable of evolution", Science Advances 3(5) (2017), e1603076, section "The GOE and its biological consequences" and Box 1 ("A simple model for the GOE"), <https://doi.org/10.1126/sciadv.1603076>, PMCID: PMC5435417. Box 1 gives the equations, the steady states and the transition at $r_1 z_1 < r_2$; the log-ratio law, the monotonicity of $x_1/x_2$ and the explicit thresholds for $z_2$ and $x_2$ are derived in the Lean proof, not stated in the source.
