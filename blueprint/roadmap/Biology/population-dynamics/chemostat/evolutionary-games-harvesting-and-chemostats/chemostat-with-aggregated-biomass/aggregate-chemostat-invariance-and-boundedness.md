# Aggregate chemostat: invariance and boundedness

This page concerns a chemostat model in which biomass is split into a planktonic form and an aggregated form. It asks whether the solutions of this model stay meaningful as concentrations, that is, whether they stay nonnegative and of bounded size.

**Setting.** In a chemostat with dilution rate $D$ and input substrate $S_{in}$, biomass occurs in a planktonic form $u$ and an aggregated (flocs or attached) form $v$ consuming substrate $s$ with unit yields:

$$\dot s = D(S_{in} - s) - \mu_u(s)u - \mu_v(s)v, \qquad \dot u = \mu_u(s)u - D_u u - \alpha(u,v)u + \beta(v)v, \qquad \dot v = \mu_v(s)v - D_v v + \alpha(u,v)u - \beta(v)v.$$

Here $\mu_u, \mu_v$ are the specific growth rates and $D_u, D_v$ the removal rates of the planktonic and aggregated forms. $\alpha(u,v)$ is the specific attachment rate of planktonic biomass and $\beta(v)$ the specific detachment rate of aggregated biomass. Assumptions: (i) $\mu_u, \mu_v$ are smooth, increasing, zero at zero, with $\mu_u(s) > \mu_v(s)$ for $s > 0$ (aggregates have less access to substrate); (ii) $D \ge D_u \ge D_v > 0$; (iii) the attachment rate $\alpha(u,v)$ is increasing, $\alpha(u,0) > 0$ for $u > 0$, and $\partial_u\alpha \ge \partial_v\alpha$; (iv) the detachment rate $\beta(v)$ is decreasing, $\beta(v) > 0$ for $v > 0$, and $v \mapsto \beta(v)v$ is increasing. The nonnegative orthant is the set of states $(s,u,v)$ with $s \ge 0$, $u \ge 0$ and $v \ge 0$.

**Lemma.** The nonnegative orthant is forward invariant and solutions are bounded.

## Sources

- ALAIN RAPAPORT, "Properties of the chemostat model with aggregated biomass", European Journal of Applied Mathematics 29 (2018), 972–990, <https://doi.org/10.1017/s0956792518000141>. Published version of arXiv:1803.02634, cited next; locators there refer to the arXiv version.
- Alain Rapaport, "Properties of the chemostat model with aggregated biomass", arXiv:1803.02634 (2018), Section 2, Lemma 1, <https://doi.org/10.48550/arXiv.1803.02634>.
