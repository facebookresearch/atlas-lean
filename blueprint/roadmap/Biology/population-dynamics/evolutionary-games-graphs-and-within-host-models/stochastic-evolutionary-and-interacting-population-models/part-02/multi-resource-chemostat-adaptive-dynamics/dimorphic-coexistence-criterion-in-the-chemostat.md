# Dimorphic coexistence criterion in the chemostat

Two distinct traits compete for several resources in the multi-resource chemostat. This page asks when both traits persist at the system's globally attracting equilibrium, in terms of the invasion fitness of each trait in a population of the other. It also gives the equations that their equilibrium densities then solve.

The trait space $\mathcal X$ is a compact subset of $\mathbb R^\ell$. There are $r$ resources, and resource $k$ is injected at rate $g_k > 0$. An individual with trait $x$ disappears from the chemostat at rate $d(x)$. Its rate of consumption of resource $k$ per unit concentration is $\eta_k(x)$, so its birth rate at resource concentrations $R = (R_1,\dots,R_r)$ is $\sum_{k=1}^r \eta_k(x) R_k$. For traits $x_1,\dots,x_n$, the [multi-resource chemostat system](global-convergence-of-the-multi-resource-chemostat-system.md) $\mathrm{CH}(n;x_1,\dots,x_n)$ is

$$\dot u_i = u_i\Big(-d(x_i) + \sum_{k=1}^r \eta_k(x_i)\,R_k\Big), \qquad \dot R_k = g_k - R_k - R_k \sum_{i=1}^n \eta_k(x_i)\,u_i,$$

where $u_i$ is the density of the population with trait $x_i$ and $R_k$ is the concentration of resource $k$. Assume (A3)–(A4), with $d$ and $\eta_k$ of class $C^2$ and positive on $\mathcal X$ (the source's (2.6)). Let $(\bar u(\mathbf x), \bar R(\mathbf x))$ be its globally attracting saturated equilibrium, $\mathbf x = (x_1,\dots,x_n)$. At this equilibrium, $\bar R_k(\mathbf x) = g_k / \big(1 + \sum_{i=1}^n \eta_k(x_i)\,\bar u_i(\mathbf x)\big)$, and every trait with $\bar u_i(\mathbf x) = 0$ has $-d(x_i) + \sum_{k=1}^r \eta_k(x_i)\,\bar R_k(\mathbf x) \le 0$. The traits **coexist** if $\bar u_i(\mathbf x) > 0$ for all $i$. The **invasion fitness** of a mutant trait $y$ in the resident community $\mathbf x$ is its per-capita growth rate at the resident resource levels,

$$f(y; x_1,\dots,x_n) = -d(y) + \sum_{k=1}^r \eta_k(y)\,\bar R_k(\mathbf x).$$

In particular, $f(x_1;x_2)$ is the invasion fitness of $x_1$ in the resident population of the single trait $x_2$. For two traits $x_1, x_2$, write $\bar u_1 = \bar u_1(x_1,x_2)$ and $\bar u_2 = \bar u_2(x_1,x_2)$.

**Proposition.** For $x_1 \neq x_2$, the traits coexist if and only if $f(x_1;x_2) > 0$ and $f(x_2;x_1) > 0$. The coexistence densities then solve

$$d(x_i) = \sum_{k=1}^r \frac{\eta_k(x_i)\,g_k}{1 + \eta_k(x_1)\bar u_1 + \eta_k(x_2)\bar u_2}, \qquad i = 1,2.$$

## Depends on

- [Global convergence of the multi-resource chemostat system](global-convergence-of-the-multi-resource-chemostat-system.md)
- [Mutual invasibility](../../../../classification-of-adaptive-dynamics-singular-str/mutual-invasibility.md)

## Proof depends on

None.

## Sources

- Nicolas Champagnat, Pierre-Emmanuel Jabin, Sylvie Méléard, "Adaptation in a stochastic multi-resources chemostat model", arXiv (2013). Proposition 3.5. <https://doi.org/10.48550/arXiv.1302.0552>. Published version: Journal de Mathématiques Pures et Appliquées 101(6) (2014), 755–788, <https://doi.org/10.1016/j.matpur.2013.10.003>; the locator refers to the arXiv version.
