# Orthant monotonicity criterion for signed graphs

This page concerns a system of ordinary differential equations whose partial derivatives have constant signs. It asks when the sign pattern of the interactions, read as a signed directed graph, decides whether the system preserves some orthant order of its state space.

**Graph of a dynamical system.** For $\dot x = f(x)$ on $\mathbb{R}^n$ (with $f$ differentiable on all of $\mathbb{R}^n$ and solutions unique and defined for $t\ge0$) where each $\partial f_j/\partial x_i$ has a constant sign, form the signed digraph $G = (V,E,w)$ with $V = \{x_1,\dots,x_n\}$ and, for $i\ne j$, an edge $x_i\to x_j$ of sign $w(x_i,x_j)=+1$ (resp. $-1$) when $\partial f_j/\partial x_i\ge0$ (resp. $\le 0$) everywhere and is nonzero somewhere. Diagonal terms $\partial f_i/\partial x_i$ give no edge (with $i=j$ allowed, every degradation term would be a negative self-loop, a closed chain of parity $-1$, and $\dot x=-x$, which is monotone, would fail the criterion below).

**Orthant orders and monotonicity.** For $s=(s_1,\dots,s_n)\in\{-1,1\}^n$, the orthant order $\preceq_s$ on $\mathbb{R}^n$ is given by $x\preceq_s y$ if and only if $s_ix_i\le s_iy_i$ for every $i$. The system is monotone with respect to a partial order $\preceq$ when, for all $t\ge0$, $x(0)\preceq y(0)$ implies $x(t)\preceq y(t)$, where $x(t)$ and $y(t)$ are the solutions with initial conditions $x(0)$ and $y(0)$.

**Closed undirected chains.** A closed undirected chain of $G$ is a sequence of vertices $x_{i_1},\dots,x_{i_r}$ with $x_{i_1}=x_{i_r}$ such that, for every $\lambda=1,\dots,r-1$, either $(x_{i_\lambda},x_{i_{\lambda+1}})\in E$ or $(x_{i_{\lambda+1}},x_{i_\lambda})\in E$. Its parity is the product of the signs $w(e)\in\{-1,+1\}$ of the edges it traverses.

**Lemma.** For $\dot x=f(x)$ on $\mathbb{R}^n$ with graph $G$ as above, the system is monotone with respect to some orthant order if and only if every closed undirected chain of $G$ (a cycle traversed ignoring edge directions) has parity $+1$.

## Proof sketch

A vertex labeling $L:V\to\{-1,1\}$ corresponds to the orthant order $\preceq_s$ with $s = L$; an edge $(u,v)$ is consistent with $L$ when $w(u,v)=L(u)L(v)$, that is, when it respects that order. If all undirected cycles have parity $+1$, a labeling with all edges consistent exists (propagate signs along a spanning forest), which is the classical Kamke-type condition for monotone systems.

## Sources

- Réka Albert, Bhaskar DasGupta, Rashmi Hegde, Gowri Sangeetha Sivanathan, Anthony Gitter, Gamze Gürsoy, Pradyut Paul and Eduardo Sontag, "Computationally efficient measure of topological redundancy of biological and social networks", *Physical Review E* 84 (2011), 036117, <https://doi.org/10.1103/physreve.84.036117>. Preprint version: arXiv:1108.6113 (2011), Section 5, Lemma 1 (quoted from DasGupta, Enciso, Sontag and Zhang 2007), <https://doi.org/10.48550/arXiv.1108.6113>.
