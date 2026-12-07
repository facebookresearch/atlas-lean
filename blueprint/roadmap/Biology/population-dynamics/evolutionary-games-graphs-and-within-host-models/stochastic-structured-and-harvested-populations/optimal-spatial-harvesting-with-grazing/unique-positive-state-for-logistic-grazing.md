# Unique positive state for logistic grazing

This page concerns the steady state of a logistically growing population that is grazed at a sigmoidal rate and harvested with a spatial effort, on a domain with a partly hostile Robin boundary. It asks when the boundary value problem for the population density has exactly one positive solution for every admissible effort.

**Model.** Let $\Omega \subset \mathbb{R}^N$ be a bounded domain with $C^2$ boundary and outward normal $\eta$. A population of density $u$ grows logistically with carrying capacity $K$, is grazed by a fixed number of grazers at the sigmoidal rate $c\,u^2/(1+u^2)$, and is harvested with spatial effort $h \in U = \{h \in L^2(\Omega) : 0 \le h \le H\}$, where $0 < H < 1$ is a constant:

$$-\Delta u = \lambda\Big[u - \frac{u^2}{K} - c\,\frac{u^2}{1+u^2} - h(x)\,u\Big] =: \lambda f_h(u) \ \text{ in } \Omega, \qquad \frac{\partial u}{\partial \eta} + q u = 0 \ \text{ on } \partial\Omega,$$

where $1/\lambda$ is the diffusion coefficient and $K, c, q > 0$. The Robin condition models a partly hostile boundary. For $h \in U$, $u_h$ denotes a positive solution $u$ of this boundary value problem, that is, the population density under the effort $h$.

**Theorem.** If $c < 2(1-H)$, there is $K^* > 0$ such that for $K > K^*$ and all sufficiently large $\lambda$ the boundary value problem has a unique positive solution $u_h$ for every $h \in U$.

## Expansion

For large $\lambda$ (small diffusion) the positive solution is close to the largest zero $r_0$ of $f_h$ away from a boundary layer. The condition $c < 2(1-H)$ with $K$ large guarantees that the grazing term creates no additional positive zeros that would destroy uniqueness. The sub- and supersolutions $u_H \le u_h \le u_0$ bracket the solution, where $u_0$ and $u_H$ are the positive solutions for the constant efforts $h \equiv 0$ and $h \equiv H$.

## Sources

- Mohan Mallick, Ardra A and Sarath Sasi, "Optimal harvesting for a logistic model with grazing", arXiv:2401.07264 (2024), Theorem 1.1, <https://doi.org/10.48550/arXiv.2401.07264>. Published version: Evolution Equations and Control Theory 14 (2025) 511–529, <https://doi.org/10.3934/eect.2024066>.
