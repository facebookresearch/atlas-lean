# Aggregate chemostat: stable coexistence state

This page concerns a chemostat in which planktonic and aggregated biomass share one removal rate, with linear attachment and constant detachment. It asks how solutions behave near the steady state at which both forms of biomass are present.

**Setting.** In a chemostat with dilution rate $D > 0$ and input substrate $S_{in} > 0$, biomass occurs in a planktonic form $u$ and an aggregated (flocs or attached) form $v$ consuming substrate $s$ with unit yields. Both forms are removed at the rate $D_u = D_v = D$, the attachment rate is $\alpha(u,v) = a(u+v)$ and the detachment rate is $\beta(v) = b$, with constants $a, b > 0$:

$$\dot s = D(S_{in} - s) - \mu_u(s)u - \mu_v(s)v, \qquad \dot u = \mu_u(s)u - D u - a(u+v)u + b v, \qquad \dot v = \mu_v(s)v - D v + a(u+v)u - b v.$$

The specific growth rates $\mu_u, \mu_v$ of the planktonic and aggregated forms are smooth, increasing, zero at zero, with $\mu_u(s) > \mu_v(s)$ for $s > 0$. A coexistence steady state is a state $(s,u,v)$ with $u > 0$ and $v > 0$ at which all three right-hand sides vanish. When $D < \mu_u(S_{in})$, the system has a unique coexistence steady state, here called $E^\star$ ([Aggregate chemostat: unique coexistence state](aggregate-chemostat-unique-coexistence-state.md)). A steady state is locally exponentially stable when the solutions that start near it converge to it exponentially fast.

**Proposition.** Let $D < \mu_u(S_{in})$, and let $E^\star$ be the coexistence steady state of the system above. Then it is locally exponentially stable.

## Sources

- ALAIN RAPAPORT, "Properties of the chemostat model with aggregated biomass", European Journal of Applied Mathematics 29 (2018), 972–990, <https://doi.org/10.1017/s0956792518000141>. Published version of arXiv:1803.02634, cited next; locators there refer to the arXiv version.
- Alain Rapaport, "Properties of the chemostat model with aggregated biomass", arXiv:1803.02634 (2018), Section 3.2, Proposition 3.2, <https://doi.org/10.48550/arXiv.1803.02634>.
