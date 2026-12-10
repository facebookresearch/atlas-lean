# Testosterone model is not orthant monotone

This page concerns a three-variable model of testosterone dynamics with one inhibitory interaction. It asks whether the model preserves any orthant order of its state space.

**Setting.** The variables $x_1,x_2,x_3$ are concentrations, and $A, K, b_1, b_2, b_3, c_1, c_2$ are positive constant parameters. For $\dot x = f(x)$ where each $\partial f_j/\partial x_i$ has a constant sign, the signed digraph $G=(V,E,w)$ has $V=\{x_1,\dots,x_n\}$ and, for $i\ne j$, an edge $x_i\to x_j$ of sign $+1$ (resp. $-1$) when $\partial f_j/\partial x_i\ge0$ (resp. $\le0$) everywhere and is nonzero somewhere; diagonal terms give no edge. For the model below, $G$ has the edges $x_1\to x_2$ and $x_2\to x_3$ of sign $+1$ and $x_3\to x_1$ of sign $-1$. A negative loop is a directed cycle of $G$ whose product of edge signs is $-1$.

**Orthant orders.** For $s=(s_1,s_2,s_3)\in\{-1,1\}^3$, the orthant order $\preceq_s$ is given by $x\preceq_s y$ if and only if $s_ix_i\le s_iy_i$ for every $i$. The system is monotone for $\preceq_s$ when, for all $t\ge0$, $x(0)\preceq_s y(0)$ implies $x(t)\preceq_s y(t)$ for the solutions $x(t)$ and $y(t)$ with these initial conditions.

**Proposition.** The testosterone model $\dot x_1 = A/(K+x_3) - b_1x_1$, $\dot x_2 = c_1x_1 - b_2x_2$, $\dot x_3 = c_2x_2 - b_3x_3$ contains a negative loop and is not monotone for any orthant order.

## Sources

- Réka Albert, Bhaskar DasGupta, Rashmi Hegde, Gowri Sangeetha Sivanathan, Anthony Gitter, Gamze Gürsoy, Pradyut Paul and Eduardo Sontag, "Computationally efficient measure of topological redundancy of biological and social networks", *Physical Review E* 84 (2011), 036117, <https://doi.org/10.1103/physreve.84.036117>. Preprint version: arXiv:1108.6113 (2011), Section 5, testosterone dynamics example, <https://doi.org/10.48550/arXiv.1108.6113>.
