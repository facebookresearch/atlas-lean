# Convergence of SD dynamics to a steady state

This page concerns the long-time behaviour of synthesis–degradation (SD) dynamics on an arbitrary labeled digraph. It asks whether the trajectories settle down as time grows when the dynamics have a steady state.

**Setting.** Let $G$ be a digraph on vertices $1,\dots,n$ (species or states) with non-negative edge labels: $e_{ij}>0$ labels an edge from $j$ to $i$, and $e_{ij}=0$ when there is no such edge. Its column-convention Laplacian $\mathcal L(G)$ has entries $(\mathcal L(G))_{ij}=e_{ij}$ for $i\ne j$ and $(\mathcal L(G))_{jj}=-\sum_{m\ne j}e_{mj}$, so $\mathbb 1^T\mathcal L(G)=0$ for the all-ones vector $\mathbb 1$. Add zeroth-order synthesis $\xrightarrow{s_i}i$ and first-order degradation $i\xrightarrow{d_i}$ at some vertices, with labels $s_i,d_i\ge0$ that are zero where the edge is absent. This gives the *synthesis–degradation (SD) dynamics*

$$\frac{d\mathbf x}{dt}=\mathcal L(G)\,\mathbf x-D\,\mathbf x+\mathbf s,\qquad D=\operatorname{diag}(d_i)\ne0,\ \ \mathbf s=(s_i)\ge0 ,$$

where $\mathbf x=(x_1,\dots,x_n)^T$ is the vector of concentrations at the vertices and $t$ is time. A *solution* is a trajectory $\mathbf x(t)$ of the SD dynamics from an initial condition $\mathbf x(0)$. A *steady state* is a vector $\mathbf x$ at which the right-hand side vanishes. A solution *converges to a steady state as $t\to\infty$* when $\mathbf x(t)$ has a limit as $t\to\infty$ and that limit is a steady state.

**Theorem.** Whenever a steady state exists, every solution converges to a steady state as $t\to\infty$.

## Expansion

Convergence uses the Gershgorin bound on the columns of $F=\mathcal L(G)-D$, which puts every eigenvalue of $F$ in the closed left half-plane and on the imaginary axis only at $0$.

This is Theorem 3.4 of the source.

## Depends on

None.

## Proof depends on

- [Unique SD steady state, strongly connected case](unique-sd-steady-state-strongly-connected-case.md)
- [Existence of SD steady states, general case](existence-of-sd-steady-states-general-case.md)

## Sources

- I. Mirzaev, D. M. Bortz, *Analytical Equilibrium Solutions of Biochemical Systems with Synthesis and Degradation*, arXiv:1404.6477 (2014). <https://doi.org/10.48550/arXiv.1404.6477> — Theorem 3.4.
