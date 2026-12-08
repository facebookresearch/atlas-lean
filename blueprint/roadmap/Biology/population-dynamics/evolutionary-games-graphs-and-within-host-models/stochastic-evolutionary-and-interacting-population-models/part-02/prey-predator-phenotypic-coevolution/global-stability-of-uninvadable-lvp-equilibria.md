# Global stability of uninvadable LVP equilibria

This page concerns the deterministic multitype Lotka–Volterra prey–predator system LVP. It asks when an equilibrium that no absent prey or predator type can invade attracts every solution that starts from positive initial conditions.

**Setting.** A community has $d$ prey types with traits $x_1,\dots,x_d$ and $m$ predator types with traits $y_1,\dots,y_m$. A prey of trait $x$ has birth rate $b(x)$, intrinsic death rate $d(x)$, competition $c(x,x')$ from a prey of trait $x'$ and predation $B(x,y)$ from a predator of trait $y$. A predator of trait $y$ dies at rate $D(y)$, and $r < 1$ is the conversion efficiency of prey into predators. The density $n_i$ of prey of trait $x_i$ and the density $h_l$ of predators of trait $y_l$ follow the system $\mathrm{LVP}(\mathbf x,\mathbf y)$:

$$\dot n_i = n_i\Big(b_i - d_i - \sum_{j}c_{ij}n_j - \sum_l B_{il}h_l\Big), \qquad \dot h_l = h_l\Big(r\sum_i B_{il}n_i - D_l\Big),$$

with $b_i = b(x_i)$, $d_i = d(x_i)$, $c_{ij} = c(x_i,x_j)$, $B_{il} = B(x_i,y_l)$, $D_l = D(y_l)$. The prey competition matrix is $C = (c_{ij})$, and $C^{T}$ is its transpose.

**Absent types and invasion fitness.** For an equilibrium $\mathbf z^\ast = (n^\ast,h^\ast)\ge0$ of LVP, $n^\ast_j$ denotes the $j$-th component of $n^\ast$ (the equilibrium density of prey type $j$, so $n^\ast_i$ is that of prey type $i$), and $h^\ast_l$ denotes the $l$-th component of $h^\ast$ (the equilibrium density of predator type $l$). A type is absent when its component is $0$. Every absent type has negative invasion fitness when

$$b_i - d_i - \sum_j c_{ij}n^\ast_j - \sum_l B_{il}h^\ast_l < 0 \ \ (n^\ast_i = 0), \qquad r\sum_i B_{il}n^\ast_i - D_l < 0 \ \ (h^\ast_l = 0).$$

These are the strict conditions (S).

**Proposition.** Assume $C + C^{T}$ is positive definite for the prey competition matrix $C = (c_{ij})$ and that every subsystem of LVP is non-degenerate. If $\mathbf z^\ast = (n^\ast,h^\ast)\ge0$ is an equilibrium such that every absent type has negative invasion fitness, that is, such that the strict conditions (S) hold, then $\mathbf z^\ast$ is globally asymptotically stable for positive initial conditions, and it is the unique such equilibrium.

## Expansion

The Lyapunov function $V(\mathbf z) = \sum_i (n_i - n^\ast_i\log n_i) + r^{-1}\sum_l (h_l - h^\ast_l\log h_l)$ (Goh's function, adapted) has derivative $-(n - n^\ast)^{T}C(n - n^\ast)$ plus negative terms from absent types: the prey–predator interaction terms cancel because the interaction matrix is $\begin{pmatrix}C & B\\ -rB^{T} & 0\end{pmatrix}$, skew in the off-diagonal blocks. Positive definiteness of $C + C^{T}$ and LaSalle's principle give global convergence.

## Sources

- Manon Costa, Céline Hauzy, Nicolas Loeuille, Sylvie Méléard, "Stochastic eco-evolutionary model of a prey-predator community", arXiv (2014). Section 3, Proposition 3.1. <https://doi.org/10.48550/arXiv.1407.3069>. Published version: Journal of Mathematical Biology 72(3) (2016), 573–622, <https://doi.org/10.1007/s00285-015-0895-y>; the locator above refers to the arXiv version.
