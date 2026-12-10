# Mutant invasion and persistence in the chemostat

A mutant trait arises in a community of coexisting resident traits in the multi-resource chemostat. This page relates the coexistence and persistence of the mutant and one resident to invasion fitnesses. It assumes that replacing that resident by the mutant still gives a coexisting community.

The trait space $\mathcal X$ is a compact subset of $\mathbb R^\ell$. There are $r$ resources, and resource $k$ is injected at rate $g_k > 0$. An individual with trait $x$ disappears from the chemostat at rate $d(x)$. Its rate of consumption of resource $k$ per unit concentration is $\eta_k(x)$, so its birth rate at resource concentrations $R = (R_1,\dots,R_r)$ is $\sum_{k=1}^r \eta_k(x) R_k$. For any number $m \ge 1$ of traits $z_1,\dots,z_m$, the [multi-resource chemostat system](global-convergence-of-the-multi-resource-chemostat-system.md) $\mathrm{CH}(m;z_1,\dots,z_m)$ is

$$\dot u_j = u_j\Big(-d(z_j) + \sum_{k=1}^r \eta_k(z_j)\,R_k\Big), \qquad \dot R_k = g_k - R_k - R_k \sum_{j=1}^m \eta_k(z_j)\,u_j,$$

where $u_j$ is the density of the population with trait $z_j$ and $R_k$ is the concentration of resource $k$. Assume (A3)–(A4), with $d$ and $\eta_k$ of class $C^2$ and positive on $\mathcal X$ (the source's (2.6)). Write $\mathbf z = (z_1,\dots,z_m)$ and let $(\bar u(\mathbf z), \bar R(\mathbf z))$, with $\bar u(\mathbf z) = (\bar u_1(\mathbf z),\dots,\bar u_m(\mathbf z)) \in \mathbb R_+^m$, be the globally attracting saturated equilibrium of $\mathrm{CH}(m;\mathbf z)$. At this equilibrium, $\bar R_k(\mathbf z) = g_k / \big(1 + \sum_{j=1}^m \eta_k(z_j)\,\bar u_j(\mathbf z)\big)$, and the equilibrium is **saturated**: every trait with $\bar u_j(\mathbf z) = 0$ has $-d(z_j) + \sum_{k=1}^r \eta_k(z_j)\,\bar R_k(\mathbf z) \le 0$. The traits $z_1,\dots,z_m$ **coexist** if $\bar u_j(\mathbf z) > 0$ for all $j$. For each $m \ge 1$, write $\mathcal D_m \subset \mathcal X^m$ for the coexistence domain, the set of $(z_1,\dots,z_m)$ whose traits coexist ($\mathcal D_1 = \mathcal X$). The **invasion fitness** of a mutant trait $y$ in the resident community $\mathbf z$ is its per-capita growth rate at the resident resource levels,

$$f(y; z_1,\dots,z_m) = -d(y) + \sum_{k=1}^r \eta_k(y)\,\bar R_k(\mathbf z).$$

Below, $\mathbf x = (x_1,\dots,x_n)$ is the resident community, $y$ is the mutant trait, and $(\mathbf x, y) = (x_1,\dots,x_n,y)$.

**Proposition.** Let $\mathbf x \in \mathcal D_n$, let $y \in \mathcal X$ differ from $x_1,\dots,x_n$, and let $i$ be such that $\mathbf x' = (x_1,\dots,x_{i-1},y,x_{i+1},\dots,x_n) \in \mathcal D_n$ (true for $y$ close to $x_i$). Write $\bar u(\mathbf x, y) \in \mathbb R_+^{n+1}$ for the saturated equilibrium densities of $\mathrm{CH}(n+1;\mathbf x,y)$, the mutant last.

1. If $(\mathbf x, y) \in \mathcal D_{n+1}$, then $f(y;\mathbf x) > 0$ and $f(x_i;\mathbf x') > 0$.
2. If $f(y;\mathbf x) > 0$ and $f(x_i;\mathbf x') > 0$, then $\bar u_i(\mathbf x, y) > 0$ and $\bar u_{n+1}(\mathbf x, y) > 0$: the mutant and $x_i$ both persist.

## Depends on

- [Global convergence of the multi-resource chemostat system](global-convergence-of-the-multi-resource-chemostat-system.md)
- [Regularity of chemostat equilibrium densities](regularity-of-chemostat-equilibrium-densities.md)

## Proof depends on

None.

## Remarks

The source's Proposition 3.7 (arXiv:1302.0552) states: "For any $\mathbf x \in \mathcal D_n$ and $y \in \mathcal X$ such that for some $i \in \{1,\ldots,n\}$, $(x_1,\ldots,x_{i-1},y,x_{i+1},\ldots,x_n) \in \mathcal D_n$ (this holds for example if $y$ is close enough to $x_i$). Then $(\mathbf x,y) = (x_1,\ldots,x_n,y) \in \mathcal D_{n+1}$ if and only if $f(y;\mathbf x) > 0$ and $f(x_i;x_1,\ldots,x_{i-1},y,x_{i+1},\ldots,x_n) > 0$." Part 1 above is the "only if" direction of this proposition; part 2 states, in place of its "if" direction, that $y$ and $x_i$ persist.

## Sources

- Nicolas Champagnat, Pierre-Emmanuel Jabin, Sylvie Méléard, "Adaptation in a stochastic multi-resources chemostat model", arXiv (2013). Proposition 3.7. <https://doi.org/10.48550/arXiv.1302.0552>. Published version: Journal de Mathématiques Pures et Appliquées 101(6) (2014), 755–788, <https://doi.org/10.1016/j.matpur.2013.10.003>; the locator refers to the arXiv version.
