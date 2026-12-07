# Existence of an optimal harvesting control

This page concerns the economic harvesting problem for the logistic grazing model. The task is to choose a spatial harvesting effort, within given bounds, that makes the profit from the harvest, minus the cost of effort, as large as possible. It asks whether a best effort exists.

**Model.** Let $\Omega \subset \mathbb{R}^N$ be a bounded domain with $C^2$ boundary and outward normal $\eta$. A population of density $u$ grows logistically with carrying capacity $K$, is grazed by a fixed number of grazers at the sigmoidal rate $c\,u^2/(1+u^2)$, and is harvested with spatial effort $h \in U = \{h \in L^2(\Omega) : 0 \le h \le H\}$, where $0 < H < 1$ is a constant:

$$-\Delta u = \lambda\Big[u - \frac{u^2}{K} - c\,\frac{u^2}{1+u^2} - h(x)\,u\Big] =: \lambda f_h(u) \ \text{ in } \Omega, \qquad \frac{\partial u}{\partial \eta} + q u = 0 \ \text{ on } \partial\Omega,$$

where $1/\lambda$ is the diffusion coefficient and $K, c, q > 0$. Assume $c < 2(1-H)$. Then there is a threshold $K^* > 0$ such that, for $K > K^*$ and all sufficiently large $\lambda$, the problem has a unique positive solution $u_h$ for every $h \in U$. Let $\lambda$ be that large. The harvest profit is

$$J(h) = \int_\Omega h(x)\,u_h(x)\,dx - \int_\Omega \big(B_1 + B_2 h(x)\big)h(x)\,dx,$$

with $B_1 > 0$ the unit cost of effort at low effort and $B_2 > 0$ the rate at which cost rises with effort.

**Theorem.** Let $c < 2(1-H)$ and let $K^*$ be the threshold above. For $K > K^*$ there exists $h^* \in U$ maximizing $J$.

## Expansion

Existence of a maximizer follows from weak compactness of $U$ and continuity of $h \mapsto u_h$.

## Sources

- Mohan Mallick, Ardra A and Sarath Sasi, "Optimal harvesting for a logistic model with grazing", arXiv:2401.07264 (2024), Theorem 1.2, <https://doi.org/10.48550/arXiv.2401.07264>. Published version: Evolution Equations and Control Theory 14 (2025) 511–529, <https://doi.org/10.3934/eect.2024066>.
