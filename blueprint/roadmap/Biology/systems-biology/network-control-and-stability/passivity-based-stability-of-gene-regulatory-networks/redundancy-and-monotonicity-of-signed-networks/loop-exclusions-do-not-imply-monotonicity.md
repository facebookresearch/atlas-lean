# Loop exclusions do not imply monotonicity

This page concerns whether excluding negative feedback loops and incoherent feed-forward loops from a signed interaction graph is enough for a system to preserve some orthant order of its state space.

**Graph of a dynamical system.** For $\dot x = f(x)$ on $\mathbb{R}^n$ (with $f$ differentiable and solutions unique and defined for $t\ge0$) where each $\partial f_j/\partial x_i$ has a constant sign, form the signed digraph $G = (V,E,w)$ with $V = \{x_1,\dots,x_n\}$ and, for $i\ne j$, an edge $x_i\to x_j$ of sign $w(x_i,x_j)=+1$ (resp. $-1$) when $\partial f_j/\partial x_i\ge0$ (resp. $\le 0$) everywhere and is nonzero somewhere. Diagonal terms $\partial f_i/\partial x_i$ give no edge. The parity of a path or cycle is the product of the signs $w(e)$ of its edges.

**Monotone systems.** For $s=(s_1,\dots,s_n)\in\{-1,1\}^n$, the orthant order $\preceq_s$ is given by $x\preceq_s y$ if and only if $s_ix_i\le s_iy_i$ for every $i$. The system is monotone when there is an orthant order $\preceq_s$ such that, for all $t\ge0$, $x(0)\preceq_s y(0)$ implies $x(t)\preceq_s y(t)$ for the solutions $x(t)$ and $y(t)$ with these initial conditions.

**Loops.** A negative feedback loop is a directed cycle of $G$ of parity $-1$. An incoherent feed-forward loop is a pair of directed paths of $G$ from one vertex $u$ to another vertex $v$ that have different parities, so that $u$ both activates and inhibits $v$.

**Proposition.** For systems $\dot x=f(x)$ with graph $G$ as above, consider the two conditions that $G$ has no negative feedback loop and that $G$ has no incoherent feed-forward loop. These two conditions together are not sufficient for monotonicity: there is a system whose graph $G$ satisfies both conditions and which is not monotone with respect to any orthant order.

## Sources

- Réka Albert, Bhaskar DasGupta, Rashmi Hegde, Gowri Sangeetha Sivanathan, Anthony Gitter, Gamze Gürsoy, Pradyut Paul and Eduardo Sontag, "Computationally efficient measure of topological redundancy of biological and social networks", *Physical Review E* 84 (2011), 036117, <https://doi.org/10.1103/physreve.84.036117>. Preprint version: arXiv:1108.6113 (2011), Section 5, the figure of a non-monotone system with no negative feedback loops and no incoherent feed-forward loops, <https://doi.org/10.48550/arXiv.1108.6113>.
