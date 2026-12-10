# Degree of monotonicity of a signed network

This page defines a measure of how close a signed interaction network is to the sign structure of a system that preserves some orthant order. The measure uses the sign consistency problem on vertex labelings.

**Graph of a dynamical system.** For $\dot x = f(x)$ on $\mathbb{R}^n$ where each $\partial f_j/\partial x_i$ has a constant sign, form the signed digraph $G = (V,E,w)$ with $V = \{x_1,\dots,x_n\}$ and, for $i\ne j$, an edge $x_i\to x_j$ of sign $w(x_i,x_j)=+1$ (resp. $-1$) when $\partial f_j/\partial x_i\ge0$ (resp. $\le 0$) everywhere and is nonzero somewhere. Diagonal terms $\partial f_i/\partial x_i$ give no edge.

**Orthant-monotone sign structures.** A closed undirected chain of $G$ is a sequence of vertices $x_{i_1},\dots,x_{i_r}$ with $x_{i_1}=x_{i_r}$ such that consecutive vertices are joined by an edge of $E$ in either direction; its parity is the product of the signs of the edges it traverses. A sign structure is orthant-monotone when the system is monotone with respect to some orthant order $\preceq_s$ (given by $x\preceq_s y$ if and only if $s_ix_i\le s_iy_i$ for every $i$), which by [Orthant monotonicity criterion for signed graphs](orthant-monotonicity-criterion-for-signed-graphs.md) holds exactly when every closed undirected chain of $G$ has parity $+1$.

**Definition.** The sign consistency problem asks for a vertex labeling $L:V\to\{-1,1\}$ maximizing the number of consistent edges $F = \{(u,v)\in E: w(u,v) = L(u)L(v)\}$. For $E\ne\emptyset$ and $F$ optimal, the degree of monotonicity is $\mathsf{M} = |F|/|E|\in(0,1]$, with $\mathsf{M} = 1$ exactly for orthant-monotone sign structures (for $E=\emptyset$ the ratio is $0/0$ and $\mathsf{M}$ is undefined). The value $\mathsf{M}=1$ is attained by every network whose closed undirected chains all have parity $+1$.

Section 5 of the source prints that the normalization “ensures that $0<\mathsf{M}<1$”; by the definition above the upper bound is attained, so the range of $\mathsf{M}$ is $(0,1]$.

## Proof sketch

A vertex labeling $L$ corresponds to the orthant order $\preceq_s$ with $s = L$; an edge is consistent when it respects that order. If all undirected cycles have parity $+1$, a labeling with all edges consistent exists (propagate signs along a spanning forest); otherwise $1-\mathsf{M}$ is the minimum fraction of edges whose removal makes the system monotone. Maximizing $|F|$ is a MAX-CUT-type problem; the source computes a labeling by a Goemans–Williamson-style semidefinite-programming relaxation. Empirically, across signaling networks, $\mathsf{M}$ is strongly negatively correlated with the topological redundancy $\mathcal{R}_{\mathrm{new}}$: more redundant networks are less monotone.

## Related topics

- [Topological redundancy of a signed network via binary transitive reduction](topological-redundancy-via-binary-transitive-reduction.md)

## Sources

- Réka Albert, Bhaskar DasGupta, Rashmi Hegde, Gowri Sangeetha Sivanathan, Anthony Gitter, Gamze Gürsoy, Pradyut Paul and Eduardo Sontag, "Computationally efficient measure of topological redundancy of biological and social networks", *Physical Review E* 84 (2011), 036117, <https://doi.org/10.1103/physreve.84.036117>. Preprint version: arXiv:1108.6113 (2011), Section 5 (the Sign Consistency problem and the definition of the degree of monotonicity), <https://doi.org/10.48550/arXiv.1108.6113>.
