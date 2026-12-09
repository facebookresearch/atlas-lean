# Regularity of chemostat equilibrium densities

In the multi-resource chemostat, every vector of traits has equilibrium population densities. This page concerns how those densities depend on the traits when the traits coexist. It also describes the shape of the set of trait vectors that coexist.

The trait space $\mathcal X$ is a compact subset of $\mathbb R^\ell$. There are $r$ resources, and resource $k$ is injected at rate $g_k > 0$. An individual with trait $x$ disappears from the chemostat at rate $d(x)$. Its rate of consumption of resource $k$ per unit concentration is $\eta_k(x)$, so its birth rate at resource concentrations $R = (R_1,\dots,R_r)$ is $\sum_{k=1}^r \eta_k(x) R_k$. For traits $x_1,\dots,x_n$, the [multi-resource chemostat system](global-convergence-of-the-multi-resource-chemostat-system.md) $\mathrm{CH}(n;x_1,\dots,x_n)$ is

$$\dot u_i = u_i\Big(-d(x_i) + \sum_{k=1}^r \eta_k(x_i)\,R_k\Big), \qquad \dot R_k = g_k - R_k - R_k \sum_{i=1}^n \eta_k(x_i)\,u_i,$$

where $u_i$ is the density of the population with trait $x_i$ and $R_k$ is the concentration of resource $k$. Assume (A3)–(A4), with $d$ and $\eta_k$ of class $C^2$ and positive on $\mathcal X$ (the source's (2.6)). Let $(\bar u(\mathbf x), \bar R(\mathbf x))$ be its globally attracting saturated equilibrium, $\mathbf x = (x_1,\dots,x_n)$. At this equilibrium, $\bar R_k(\mathbf x) = g_k / \big(1 + \sum_{i=1}^n \eta_k(x_i)\,\bar u_i(\mathbf x)\big)$, and every trait with $\bar u_i(\mathbf x) = 0$ has $-d(x_i) + \sum_{k=1}^r \eta_k(x_i)\,\bar R_k(\mathbf x) \le 0$. The traits **coexist** if $\bar u_i(\mathbf x) > 0$ for all $i$. For each $n \ge 1$, write $\mathcal D_n \subset \mathcal X^n$ for the coexistence domain, which is the set of $(x_1,\dots,x_n)$ whose traits coexist ($\mathcal D_1 = \mathcal X$). Regard $\bar u$ as the map $\mathbf x \mapsto \bar u(\mathbf x) \in \mathbb R_+^n$.

**Lemma.** The map $\bar u$ is $C^2$ and bounded on $\mathcal D_n$, and $\mathcal D_n$ is open.

## Depends on

- [Global convergence of the multi-resource chemostat system](global-convergence-of-the-multi-resource-chemostat-system.md)

## Proof depends on

None.

## Expansion

Smoothness of $\bar u$ on $\mathcal D_n$ follows from the implicit function theorem applied to the equilibrium equations.

## Sources

- Nicolas Champagnat, Pierre-Emmanuel Jabin, Sylvie Méléard, "Adaptation in a stochastic multi-resources chemostat model", arXiv (2013). Lemma 3.6. <https://doi.org/10.48550/arXiv.1302.0552>. Published version: Journal de Mathématiques Pures et Appliquées 101(6) (2014), 755–788, <https://doi.org/10.1016/j.matpur.2013.10.003>; the locator refers to the arXiv version.
