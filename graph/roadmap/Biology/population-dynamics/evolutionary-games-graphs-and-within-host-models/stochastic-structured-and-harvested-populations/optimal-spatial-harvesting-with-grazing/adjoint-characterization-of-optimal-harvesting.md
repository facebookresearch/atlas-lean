# Adjoint characterization of optimal harvesting

This page concerns the first-order necessary condition for the optimal harvesting problem of the logistic grazing model. It asks how an optimal spatial effort is expressed through the population density it produces and through the solution of an associated linear adjoint problem.

**Model.** Let $\Omega \subset \mathbb{R}^N$ be a bounded domain with $C^2$ boundary and outward normal $\eta$. A population of density $u$ grows logistically with carrying capacity $K$, is grazed by a fixed number of grazers at the sigmoidal rate $c\,u^2/(1+u^2)$, and is harvested with spatial effort $h \in U = \{h \in L^2(\Omega) : 0 \le h \le H\}$, where $0 < H < 1$ is a constant:

$$-\Delta u = \lambda\Big[u - \frac{u^2}{K} - c\,\frac{u^2}{1+u^2} - h(x)\,u\Big] =: \lambda f_h(u) \ \text{ in } \Omega, \qquad \frac{\partial u}{\partial \eta} + q u = 0 \ \text{ on } \partial\Omega,$$

where $1/\lambda$ is the diffusion coefficient and $K, c, q > 0$. When $c < 2(1-H)$ and $K$, $\lambda$ are large, the problem has a unique positive solution for every $h \in U$, and $u_h$ denotes this solution. The harvest profit is

$$J(h) = \int_\Omega h(x)\,u_h(x)\,dx - \int_\Omega \big(B_1 + B_2 h(x)\big)h(x)\,dx,$$

with $B_1 > 0$ the unit cost of effort at low effort and $B_2 > 0$ the rate at which cost rises with effort. An optimal control is an $h \in U$ that maximizes $J$ over $U$.

**Theorem.** If $c < 2(1-H)$ and $K$, $\lambda$ are large, any optimal control satisfies

$$h(x) = \min\Big\{H,\ \max\Big\{0,\ \frac{u_h - \lambda\,p\,u_h - B_1}{2B_2}\Big\}\Big\},$$

where $p \in H^2(\Omega)$ solves the adjoint problem

$$-\Delta p - \lambda\Big(p - \frac{2u_h p}{K} - \frac{2c\,u_h}{(1+u_h^2)^2}\,p - h(x)\,p\Big) = h(x) \ \text{ in } \Omega, \qquad \frac{\partial p}{\partial\eta} + q p = 0 \ \text{ on } \partial\Omega.$$

## Remarks

The source's claims beyond the statement above. The source's Theorem 1.3 states the characterization as $h=\min\{H,\max\{0,(u_h-pu_h-B_1)/(2B_2)\}\}$, without a factor $\lambda$; its derivation in Section 4 ends with $h=\min\{H,\max\{0,(u_h-\lambda pu_h-B_1)/(2B_2)\}\}$, the form stated above, and Section 5 uses that form (Theorem 1.3; the characterization at the end of Section 4; Section 5).

## Sources

- Mohan Mallick, Ardra A and Sarath Sasi, "Optimal harvesting for a logistic model with grazing", arXiv:2401.07264 (2024), Section 1 (the problem, $U$ and $J$), Theorem 1.3, the characterization at the end of Section 4, and Section 5, <https://doi.org/10.48550/arXiv.2401.07264>. Published version: Evolution Equations and Control Theory 14 (2025) 511–529, <https://doi.org/10.3934/eect.2024066>.
