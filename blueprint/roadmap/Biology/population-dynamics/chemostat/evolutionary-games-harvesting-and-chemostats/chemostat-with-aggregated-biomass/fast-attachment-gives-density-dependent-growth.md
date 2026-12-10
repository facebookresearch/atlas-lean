# Fast attachment gives density-dependent growth

This page concerns a chemostat with planktonic and aggregated biomass in which attachment and detachment are much faster than growth and removal. It asks which model the substrate and the total biomass follow on the slow time scale.

**Setting.** In a chemostat with dilution rate $D$ and input substrate $S_{in}$, biomass occurs in a planktonic form $u$ and an aggregated (flocs or attached) form $v$ consuming substrate $s$ with unit yields. Attachment and detachment are fast, with a small parameter $\varepsilon > 0$:

$$\dot s = D(S_{in} - s) - \mu_u(s)u - \mu_v(s)v, \qquad \dot u = \mu_u(s)u - D_u u - \varepsilon^{-1}(\alpha(u,v)u - \beta(v)v), \qquad \dot v = \mu_v(s)v - D_v v + \varepsilon^{-1}(\alpha(u,v)u - \beta(v)v).$$

Here $\mu_u, \mu_v$ are the specific growth rates and $D_u, D_v$ the removal rates of the planktonic and aggregated forms, $\alpha(u,v)$ is the attachment rate and $\beta(v)$ the detachment rate. Assumptions: (i) $\mu_u, \mu_v$ are smooth, increasing, zero at zero, with $\mu_u(s) > \mu_v(s)$ for $s > 0$ (aggregates have less access to substrate); (ii) $D \ge D_u \ge D_v > 0$; (iii) the attachment rate $\alpha(u,v)$ is increasing, $\alpha(u,0) > 0$ for $u > 0$, and $\partial_u\alpha \ge \partial_v\alpha$; (iv) the detachment rate $\beta(v)$ is decreasing, $\beta(v) > 0$ for $v > 0$, and $v \mapsto \beta(v)v$ is increasing.

Let $x = u + v$ be the total biomass and $p = u/x$ the free fraction. With $x$ held fixed, the fast dynamics of $p$ are $\dot p = \varepsilon^{-1} g(x,p)$ with $g(x,p) = -\alpha(px,(1-p)x)\,p + \beta((1-p)x)\,(1-p)$. For every $x > 0$, $\bar p(x) \in (0,1)$ is the unique zero of $g(x,\cdot)$, and it is globally asymptotically stable for the fast dynamics ([Fast attachment: unique stable free fraction](fast-attachment-unique-stable-free-fraction.md)). The slow dynamics are the equations for $(s,x)$ that result when $p$ is replaced by $\bar p(x)$, that is, when $\varepsilon$ is set to $0$. Tikhonov's theorem is the singular-perturbation result that, when this fast equilibrium is globally asymptotically stable, the solutions $(s,x)$ of the full system converge to those of the slow dynamics as $\varepsilon \to 0$, uniformly on bounded time intervals.

**Theorem.** Suppose attachment and detachment are fast. By Tikhonov's theorem the slow dynamics are those of a chemostat with **density-dependent growth**

$$\dot s = D(S_{in} - s) - \mu(s,x)\,x, \qquad \dot x = \mu(s,x)\,x - d(x)\,x,$$

with $\mu(s,x) = \bar p(x)\mu_u(s) + (1 - \bar p(x))\mu_v(s)$, decreasing in $x$, and $d(x) = \bar p(x)D_u + (1 - \bar p(x))D_v$, which is constant when removal rates are equal, $D_u = D_v$ (equal to $D$ when $D_u = D_v = D$), and decreasing in $x$ when $D_v < D_u$.

## Expansion

The fraction $\bar p(x)$ of free biomass decreases with total biomass because aggregation is driven by encounters, so a denser culture spends more of its biomass in the slower-growing aggregated form: this is a mechanistic derivation of the Contois-type growth laws $\mu(s,x)$ used empirically in wastewater treatment. With distinct removal rates, let $\lambda_u, \lambda_v$ be the break-even concentrations, $\mu_u(\lambda_u) = D_u$ and $\mu_v(\lambda_v) = D_v$; unlike the equal-rate case, where $\lambda_u < \lambda_v$, either order can now occur. Besides washout $(S_{in},0)$, a positive equilibrium must satisfy $s^\star = S_{in} - x^\star d(x^\star)/D$ and $\mu(s^\star,x^\star) = d(x^\star)$, which forces $s^\star \in [\min(\lambda_u,\lambda_v), \max(\lambda_u,\lambda_v)]$ and reduces existence to the zeros of a scalar function $\Gamma(x) = S_{in} - x\,d(x)/D - \phi(x)$, where $\phi(x)$ solves $\mu(\phi(x),x) = d(x)$. A density-dependent removal rate of this kind had not previously been derived for chemostat models.

## Sources

- ALAIN RAPAPORT, "Properties of the chemostat model with aggregated biomass", European Journal of Applied Mathematics 29 (2018), 972–990, <https://doi.org/10.1017/s0956792518000141>. Published version of arXiv:1803.02634, cited next; locators there refer to the arXiv version.
- Alain Rapaport, "Properties of the chemostat model with aggregated biomass", arXiv:1803.02634 (2018), Section 4 (reduced model and Remark) and Section 5 (reduced model with removal rate $d(x)$), <https://doi.org/10.48550/arXiv.1803.02634>.
