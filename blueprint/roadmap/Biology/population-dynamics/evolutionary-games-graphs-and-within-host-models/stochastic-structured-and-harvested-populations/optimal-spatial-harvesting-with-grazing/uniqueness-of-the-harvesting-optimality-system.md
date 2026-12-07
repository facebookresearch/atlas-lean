# Uniqueness of the harvesting optimality system

This page concerns the optimality system of the harvesting problem for the logistic grazing model. The system couples the state equation, the adjoint equation and the formula for the effort. It asks when this coupled system has only one solution, so that it singles out one optimal control.

**Model.** Let $\Omega \subset \mathbb{R}^N$ be a bounded domain with $C^2$ boundary and outward normal $\eta$. A population of density $u$ grows logistically with carrying capacity $K$, is grazed by a fixed number of grazers at the sigmoidal rate $c\,u^2/(1+u^2)$, and is harvested with spatial effort $h \in U = \{h \in L^2(\Omega) : 0 \le h \le H\}$, where $0 < H < 1$ is a constant. Here $1/\lambda$ is the diffusion coefficient and $K, c, q > 0$. The harvest profit is

$$J(h) = \int_\Omega h(x)\,u_h(x)\,dx - \int_\Omega \big(B_1 + B_2 h(x)\big)h(x)\,dx,$$

with $B_1 > 0$ the unit cost of effort at low effort and $B_2 > 0$ the rate at which cost rises with effort. Let $c < 2(1-H)$ and let $K$ and $\lambda$ be large.

**Optimality system.** For $h \in U$, a population density $u_h$ and an adjoint function $p$, the optimality system consists of these three items:

1. the state equation
$$-\Delta u_h = \lambda\Big[u_h - \frac{u_h^2}{K} - c\,\frac{u_h^2}{1+u_h^2} - h(x)\,u_h\Big] \ \text{ in } \Omega, \qquad \frac{\partial u_h}{\partial \eta} + q u_h = 0 \ \text{ on } \partial\Omega;$$
2. the adjoint equation
$$-\Delta p - \lambda\Big(p - \frac{2u_h p}{K} - \frac{2c\,u_h}{(1+u_h^2)^2}\,p - h(x)\,p\Big) = h(x) \ \text{ in } \Omega, \qquad \frac{\partial p}{\partial\eta} + q p = 0 \ \text{ on } \partial\Omega;$$
3. the characterization
$$h(x) = \min\Big\{H,\ \max\Big\{0,\ \frac{u_h - \lambda\,p\,u_h - B_1}{2B_2}\Big\}\Big\}.$$

**Theorem.** For $N \in \{2,3\}$ and $B_2$ large, the optimality system (state equation, adjoint equation and the characterization of item 3) for $(h, p, u_h)$ with $u_h > 0$ has a unique solution.

## Expansion

An $L^\infty$ bound $\|p\|_\infty \le M'/B_2$, with $M'$ a constant that does not depend on $B_2$, makes the optimality map a contraction when $B_2$ is large.

## Sources

- Mohan Mallick, Ardra A and Sarath Sasi, "Optimal harvesting for a logistic model with grazing", arXiv:2401.07264 (2024), Theorem 1.4, <https://doi.org/10.48550/arXiv.2401.07264>. Published version: Evolution Equations and Control Theory 14 (2025) 511–529, <https://doi.org/10.3934/eect.2024066>.
