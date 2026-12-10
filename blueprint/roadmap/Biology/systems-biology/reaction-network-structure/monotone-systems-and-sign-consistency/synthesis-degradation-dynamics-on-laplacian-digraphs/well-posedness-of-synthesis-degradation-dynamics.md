# Well-posedness of synthesis–degradation dynamics

This page concerns the synthesis–degradation (SD) dynamics on a labeled digraph. These are linear Laplacian dynamics with added zeroth-order synthesis and first-order degradation. The page asks whether these dynamics fix one trajectory from each initial condition.

**Setting.** Let $G$ be a digraph on vertices $1,\dots,n$ (species or states) with non-negative edge labels: $e_{ij}>0$ labels an edge from $j$ to $i$, and $e_{ij}=0$ when there is no such edge. Its column-convention Laplacian $\mathcal L(G)$ has entries $(\mathcal L(G))_{ij}=e_{ij}$ for $i\ne j$ and $(\mathcal L(G))_{jj}=-\sum_{m\ne j}e_{mj}$, so $\mathbb 1^T\mathcal L(G)=0$ for the all-ones vector $\mathbb 1$. Add zeroth-order synthesis $\xrightarrow{s_i}i$ and first-order degradation $i\xrightarrow{d_i}$ at some vertices, with labels $s_i,d_i\ge0$ that are zero where the edge is absent. This gives the *synthesis–degradation (SD) dynamics*

$$\frac{d\mathbf x}{dt}=\mathcal L(G)\,\mathbf x-D\,\mathbf x+\mathbf s,\qquad D=\operatorname{diag}(d_i)\ne0,\ \ \mathbf s=(s_i)\ge0 ,$$

where $\mathbf x=(x_1,\dots,x_n)^T$ is the vector of concentrations at the vertices and $t$ is time.

**Proposition.** The SD dynamics have a unique solution for each initial condition.

## Expansion

Existence and uniqueness of trajectories is immediate because the vector field is affine. This is Proposition 3.1 of the source.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Mirzaev, D. M. Bortz, *Analytical Equilibrium Solutions of Biochemical Systems with Synthesis and Degradation*, arXiv:1404.6477 (2014). <https://doi.org/10.48550/arXiv.1404.6477> — Proposition 3.1.
