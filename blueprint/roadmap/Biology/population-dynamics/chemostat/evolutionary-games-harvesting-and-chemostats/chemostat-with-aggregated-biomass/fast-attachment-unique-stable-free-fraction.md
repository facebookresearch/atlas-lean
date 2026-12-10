# Fast attachment: unique stable free fraction

This page concerns a chemostat with planktonic and aggregated biomass in which attachment and detachment are much faster than growth and removal. It asks what the fraction of free biomass settles to when the total biomass is held fixed.

**Setting.** Biomass occurs in a planktonic form $u$ and an aggregated (flocs or attached) form $v$. The attachment rate $\alpha(u,v)$ is increasing, $\alpha(u,0) > 0$ for $u > 0$, and $\partial_u\alpha \ge \partial_v\alpha$. The detachment rate $\beta(v)$ is decreasing, $\beta(v) > 0$ for $v > 0$, and $v \mapsto \beta(v)v$ is increasing. Let $x = u + v$ be the total biomass and $p = u/x$ the free (planktonic) fraction. Attachment and detachment are fast when their terms $\alpha(u,v)u$ and $\beta(v)v$ in the equations for $u$ and $v$ are multiplied by $\varepsilon^{-1}$, with $\varepsilon > 0$ small. Then the fast dynamics of $p$, with $x$ held fixed, are $\dot p = \varepsilon^{-1} g(x,p)$ with

$$g(x,p) = -\alpha(px,(1-p)x)\,p + \beta((1-p)x)\,(1-p).$$

Linear attachment means $\alpha(u,v) = a(u+v)$ and $\beta(v) = b$, with constants $a, b > 0$.

**Proposition.** Let $x = u + v$ and $p = u/x$, and suppose attachment and detachment are fast, $\dot p = \varepsilon^{-1} g(x,p)$. Then for every $x > 0$ there is a unique $\bar p(x) \in (0,1)$ with $g(x,\bar p(x)) = 0$; it is $C^1$, strictly decreasing, and globally asymptotically stable for the fast dynamics (for linear attachment, $\bar p(x) = 1/(1 + a x/b)$).

## Expansion

Uniqueness and global stability of $\bar p$ follow from $g(x,0) = \beta > 0$, $g(x,1) = -\alpha(x,0) < 0$ and $\partial_p g < 0$; the implicit function theorem gives $\bar p' < 0$.

## Sources

- ALAIN RAPAPORT, "Properties of the chemostat model with aggregated biomass", European Journal of Applied Mathematics 29 (2018), 972–990, <https://doi.org/10.1017/s0956792518000141>. Published version of arXiv:1803.02634, cited next; locators there refer to the arXiv version.
- Alain Rapaport, "Properties of the chemostat model with aggregated biomass", arXiv:1803.02634 (2018), Section 4, Proposition 4.1 and the formula for linear attachment after it, <https://doi.org/10.48550/arXiv.1803.02634>.
