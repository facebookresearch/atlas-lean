# Logarithmic extinction of absent sub-populations

This page concerns the individual-based prey–predator birth–death process with population scale $K$, started near the stable equilibrium of its deterministic limit. It asks how fast the types that are absent at this equilibrium disappear from the stochastic community.

**Individual-based model.** A community has $d$ prey types with traits $x_1,\dots,x_d$ and $m$ predator types with traits $y_1,\dots,y_m$, and $\mathbf Z^K = K^{-1}(N^K_1,\dots,N^K_d,H^K_1,\dots,H^K_m)$ is the rescaled vector of their numbers. Here $N^K_i$ is the number of prey of trait $x_i$, $H^K_l$ is the number of predators of trait $y_l$, and $K$ is a parameter that scales the population sizes. A prey of trait $x$ gives birth at rate $b(x)$ and dies at rate $d(x) + \sum_i c(x,x_i)N^K_i/K + \sum_l B(x,y_l)H^K_l/K$ (intrinsic death, competition, predation); a predator of trait $y$ gives birth at rate $r\sum_iB(x_i,y)N^K_i/K$ (conversion efficiency $r < 1$) and dies at rate $D(y)$.

**Assumptions.** Assume (Assumption A of the source) that $b$, $d$, $c$, $B$ and $D$ are continuous, positive and bounded, with $c$, $B$ and $D$ bounded below by positive constants, and (Assumption B) that $\sup_K\mathbb E\big[(N^K(0)/K)^3 + (H^K(0)/K)^3\big] < \infty$, where $N^K = \sum_iN^K_i$, $H^K = \sum_lH^K_l$ and $\mathbb E$ is expectation.

**Deterministic limit and its equilibrium.** On finite time intervals, $\mathbf Z^K$ is close for large $K$ to the solution $(n,h)$ of the system $\mathrm{LVP}(\mathbf x,\mathbf y)$:

$$\dot n_i = n_i\Big(b_i - d_i - \sum_{j}c_{ij}n_j - \sum_l B_{il}h_l\Big), \qquad \dot h_l = h_l\Big(r\sum_i B_{il}n_i - D_l\Big),$$

with $b_i = b(x_i)$, $d_i = d(x_i)$, $c_{ij} = c(x_i,x_j)$, $B_{il} = B(x_i,y_l)$, $D_l = D(y_l)$. Assume that $C + C^{T}$ is positive definite for the prey competition matrix $C = (c_{ij})$, that every subsystem of LVP is non-degenerate, and that $\mathrm{LVP}(\mathbf x,\mathbf y)$ has a unique globally asymptotically stable equilibrium $\mathbf z^\ast = (n^\ast,h^\ast)$. Here $n^\ast_i$ denotes the $i$-th component of $n^\ast$ and $h^\ast_l$ denotes the $l$-th component of $h^\ast$.

**Terms.** Starting near $\mathbf z^\ast$ means that $\mathbf Z^K(0)$ lies in the ball of small radius $\varepsilon''>0$ in $\mathbb R^{d+m}$ centred at $\mathbf z^\ast$. The sub-populations absent at equilibrium are the prey of the types $i$ with $n^\ast_i = 0$ and the predators of the types $l$ with $h^\ast_l = 0$. They go extinct within time $O(\log K)$ when there is a constant $a>0$ such that, with probability tending to $1$ as $K\to\infty$, at some time at most $a\log K$ (natural logarithm) all their numbers $N^K_i$ and $H^K_l$ are $0$.

**Proposition.** Starting near the equilibrium $\mathbf z^\ast$, sub-populations absent at equilibrium go extinct within time $O(\log K)$.

## Sources

- Manon Costa, Céline Hauzy, Nicolas Loeuille, Sylvie Méléard, "Stochastic eco-evolutionary model of a prey-predator community", arXiv (2014). Section 4, Proposition 4.4. <https://doi.org/10.48550/arXiv.1407.3069>. Published version: Journal of Mathematical Biology 72(3) (2016), 573–622, <https://doi.org/10.1007/s00285-015-0895-y>; the locator above refers to the arXiv version.
