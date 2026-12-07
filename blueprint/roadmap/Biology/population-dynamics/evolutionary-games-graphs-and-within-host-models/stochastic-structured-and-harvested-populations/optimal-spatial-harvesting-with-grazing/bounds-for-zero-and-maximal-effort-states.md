# Bounds for zero and maximal effort states

This page concerns the positive steady states of the logistic grazing model at the two extreme constant harvesting efforts, no harvesting and maximal harvesting. It asks how these two states compare with each other and with the carrying capacity when diffusion is small.

**Model.** Let $\Omega \subset \mathbb{R}^N$ be a bounded domain with $C^2$ boundary and outward normal $\eta$. A population of density $u$ grows logistically with carrying capacity $K$, is grazed by a fixed number of grazers at the sigmoidal rate $c\,u^2/(1+u^2)$, and is harvested with spatial effort $h \in U = \{h \in L^2(\Omega) : 0 \le h \le H\}$, where $0 < H < 1$ is a constant:

$$-\Delta u = \lambda\Big[u - \frac{u^2}{K} - c\,\frac{u^2}{1+u^2} - h(x)\,u\Big] =: \lambda f_h(u) \ \text{ in } \Omega, \qquad \frac{\partial u}{\partial \eta} + q u = 0 \ \text{ on } \partial\Omega,$$

where $1/\lambda$ is the diffusion coefficient and $K, c, q > 0$. Assume $c < 2(1-H)$ and $K > K^*$. Here $K^* > 0$ is a threshold such that, for $K > K^*$ and all sufficiently large $\lambda$, the problem has a unique positive solution $u_h$ for every $h \in U$. Let $u_0$ and $u_H$ denote $u_h$ for the constant efforts $h \equiv 0$ and $h \equiv H$.

**Proposition.** For all sufficiently large $\lambda$, $\frac{K(1-H)}{2} < u_H < u_0 < K$ on $\overline\Omega$.

## Expansion

For large $\lambda$ (small diffusion) the positive solution is close to the largest zero $r_0$ of $f_h$ away from a boundary layer. The states $u_H \le u_h \le u_0$ act as sub- and supersolutions that bracket the solution $u_h$.

## Sources

- Mohan Mallick, Ardra A and Sarath Sasi, "Optimal harvesting for a logistic model with grazing", arXiv:2401.07264 (2024), Proposition 2.4, <https://doi.org/10.48550/arXiv.2401.07264>. Published version: Evolution Equations and Control Theory 14 (2025) 511–529, <https://doi.org/10.3934/eect.2024066>.
