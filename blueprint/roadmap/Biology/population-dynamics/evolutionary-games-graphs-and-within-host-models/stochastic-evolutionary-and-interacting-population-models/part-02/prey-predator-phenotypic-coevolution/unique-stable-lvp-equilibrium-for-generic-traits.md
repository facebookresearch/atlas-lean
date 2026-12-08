# Unique stable LVP equilibrium for generic traits

This page concerns the deterministic multitype Lotka–Volterra prey–predator system LVP as a function of the prey and predator traits. It asks whether, for typical trait values, the system has one equilibrium that attracts all solutions.

**Setting.** A community has $d$ prey types with traits $x_1,\dots,x_d$ in a prey trait space $\mathcal X$ and $m$ predator types with traits $y_1,\dots,y_m$ in a predator trait space $\mathcal Y$, and $(\mathbf x,\mathbf y) = (x_1,\dots,x_d,y_1,\dots,y_m)\in\mathcal X^d\times\mathcal Y^m$. A prey of trait $x$ has birth rate $b(x)$, intrinsic death rate $d(x)$, competition $c(x,x')$ from a prey of trait $x'$ and predation $B(x,y)$ from a predator of trait $y$; $B$ is the predation kernel. A predator of trait $y$ dies at rate $D(y)$, and $r < 1$ is the conversion efficiency of prey into predators. The density $n_i$ of prey of trait $x_i$ and the density $h_l$ of predators of trait $y_l$ follow the system $\mathrm{LVP}(\mathbf x,\mathbf y)$:

$$\dot n_i = n_i\Big(b_i - d_i - \sum_{j}c_{ij}n_j - \sum_l B_{il}h_l\Big), \qquad \dot h_l = h_l\Big(r\sum_i B_{il}n_i - D_l\Big),$$

with $b_i = b(x_i)$, $d_i = d(x_i)$, $c_{ij} = c(x_i,x_j)$, $B_{il} = B(x_i,y_l)$, $D_l = D(y_l)$. The prey competition matrix is $C = (c_{ij})$, and $C^{T}$ is its transpose.

**Invasion fitness functions.** For a community state $\mathbf z = (n,h)$ with components $n_i$ and $h_l$, the invasion fitness of a prey of trait $x\in\mathcal X$ is $s(x;\mathbf z) = b(x) - d(x) - \sum_i c(x,x_i)n_i - \sum_l B(x,y_l)h_l$, and that of a predator of trait $y\in\mathcal Y$ is $F(y;\mathbf z) = r\sum_i B(x_i,y)n_i - D(y)$. Their zero sets in trait space are $\{x\in\mathcal X: s(x;\mathbf z)=0\}$ and $\{y\in\mathcal Y: F(y;\mathbf z)=0\}$. These zero sets are Lebesgue-null when they have Lebesgue measure zero for every $(\mathbf x,\mathbf y)$ and every equilibrium $\mathbf z\ge0$ of $\mathrm{LVP}(\mathbf x,\mathbf y)$ at which no absent type has positive invasion fitness. "Almost every $(\mathbf x,\mathbf y)$" refers to Lebesgue measure on $\mathcal X^d\times\mathcal Y^m$.

**Strict conditions.** For an equilibrium $\mathbf z^\ast = (n^\ast,h^\ast)\ge0$ of LVP, $n^\ast_j$ denotes the $j$-th component of $n^\ast$ (so $n^\ast_i$ is the $i$-th one), and $h^\ast_l$ denotes the $l$-th component of $h^\ast$. The strict conditions (S) are

$$b_i - d_i - \sum_j c_{ij}n^\ast_j - \sum_l B_{il}h^\ast_l < 0 \ \ (n^\ast_i = 0), \qquad r\sum_i B_{il}n^\ast_i - D_l < 0 \ \ (h^\ast_l = 0).$$

**Theorem.** Assume $C + C^{T}$ is positive definite for the prey competition matrix $C = (c_{ij})$ and that every subsystem of LVP is non-degenerate. If the predation kernel is positive, $B(x,y)>0$ for all traits, and the zero sets of the invasion fitness functions in trait space are Lebesgue-null, then for almost every $(\mathbf x,\mathbf y)$ the system $\mathrm{LVP}(\mathbf x,\mathbf y)$ has a unique globally asymptotically stable equilibrium, and it satisfies the strict conditions (S).

## Expansion

Equilibria with sign conditions on invasion fitnesses are exactly solutions of a linear complementarity problem, whose solvability for this block structure gives existence.

## Sources

- Manon Costa, Céline Hauzy, Nicolas Loeuille, Sylvie Méléard, "Stochastic eco-evolutionary model of a prey-predator community", arXiv (2014). Section 3, Theorem 3.4. <https://doi.org/10.48550/arXiv.1407.3069>. Published version: Journal of Mathematical Biology 72(3) (2016), 573–622, <https://doi.org/10.1007/s00285-015-0895-y>; the locator above refers to the arXiv version.
