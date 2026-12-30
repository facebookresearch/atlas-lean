# Bistability of the wave-pinning reaction term

This page is about the membrane reaction term of the bulk-surface wave-pinning model when the cytosolic level is held fixed. It asks how many steady activity levels the membrane kinetics can have, and which of them are stable.

**Model.** Let $\Omega \subset \mathbb{R}^d$ ($d = 2,3$) be a cell with smooth membrane $\Gamma = \partial\Omega$ and outward normal $\mathbf{n}$. A small GTPase switches between an inactive cytosolic form $b(\mathbf{x},t)$, diffusing in the bulk, and an active membrane-bound form $a(\mathbf{x},t)$, diffusing on the membrane. All reactions occur on $\Gamma$:

$$\partial_t b = D_b \Delta b \ \text{ in } \Omega, \qquad -D_b\, \mathbf{n}\cdot\nabla b = f(a,b) \ \text{ on } \Gamma, \qquad \partial_t a = D_a \Delta_\Gamma a + f(a,b) \ \text{ on } \Gamma,$$

where $\Delta$ is the Laplacian, $\Delta_\Gamma$ is the Laplace–Beltrami operator, $D_b \gg D_a > 0$ are the diffusion coefficients of $b$ and $a$, and

$$f(a,b) = \omega\Big(k_0 + \frac{\gamma a^n}{K^n + a^n}\Big) b - \beta a, \qquad \omega = \frac{|\Omega|}{|\Gamma|},$$

with $|\Omega|$ the volume of the cell, $|\Gamma|$ the area of its membrane, basal and cooperative activation rates $k_0, \gamma > 0$, Hill coefficient $n$, half-saturation $K > 0$ and inactivation rate $\beta > 0$. Here $\bar b$ is a fixed value of the cytosolic level $b$, $a_1(\bar b), a_2(\bar b), a_3(\bar b)$ are zeros of $a \mapsto f(a, \bar b)$, and $\partial_a f$ is the partial derivative of $f$ with respect to $a$.

**Proposition.** *Bistability.* Let $n = 2$ and $\gamma > 8k_0$ (the source's (11), a necessary condition for bistability). There are $0 < b_1 < b_2$ such that for each fixed $\bar b \in (b_1, b_2)$ the map $a \mapsto f(a, \bar b)$ can have up to three zeros, and when it has three, $a_1(\bar b) < a_2(\bar b) < a_3(\bar b)$, they satisfy $\partial_a f(a_1, \bar b) < 0, \qquad \partial_a f(a_2, \bar b) > 0, \qquad \partial_a f(a_3, \bar b) < 0,$ so the membrane kinetics at fixed cytosolic level are bistable, with stable low and high activity states.

## Remarks

The source's claims beyond the statement above. Mass conservation plus bistability plus the disparity $D_b \gg D_a$ is the wave-pinning mechanism: a front between the high and low states of $a$ travels on the membrane while consuming the fast-diffusing bulk pool, until $b$ drops to the level where the front stalls, leaving a polarized steady state (Cusseddu, Edelstein-Keshet, Mackenzie and Portet 2018, Sections 1 and 3).

## Sources

- D. Cusseddu, L. Edelstein-Keshet, J. A. Mackenzie and S. Portet, "A coupled bulk-surface model for cell polarisation", arXiv:1809.04535 (2018), Section 2 (model, Theorem 2.1), Section 2.1, Proposition 2.2 and condition (11), Sections 1 and 3, <https://doi.org/10.48550/arXiv.1809.04535>.
