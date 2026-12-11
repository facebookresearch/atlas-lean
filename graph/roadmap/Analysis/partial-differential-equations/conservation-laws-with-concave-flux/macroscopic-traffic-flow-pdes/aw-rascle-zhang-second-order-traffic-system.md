# Aw–Rascle–Zhang second-order traffic system

The Aw–Rascle–Zhang (ARZ) system couples conservation of vehicles with transport of the Lagrangian marker $w = v + p(\rho)$: a $2 \times 2$ system of conservation laws in the density $\rho$ and the generalized momentum $y = \rho w$.

Let $p \in C^0([0, \infty)) \cap C^2((0, \infty))$ be a **pressure function** with $p(0) = 0$, $p'(\rho) > 0$ and $2 p'(\rho) + \rho\, p''(\rho) > 0$ for every $\rho > 0$; for example $p(\rho) = \rho^\gamma$ with $\gamma > 0$. For a density $\rho \ge 0$ and a velocity $v$, the **Lagrangian marker** is $w = v + p(\rho)$ and the **generalized momentum** is $y = \rho w = \rho(v + p(\rho))$. The **homogeneous Aw–Rascle–Zhang system** is

$$
\partial_t \rho + \partial_x(\rho v) = 0, \qquad \partial_t\bigl(\rho(v + p(\rho))\bigr) + \partial_x\bigl(\rho v (v + p(\rho))\bigr) = 0, \qquad t > 0,\ x \in \mathbb{R}.
$$

For smooth solutions with $\rho > 0$ it is equivalent to the system $\partial_t \rho + \partial_x(\rho v) = 0$, $\partial_t(v + p(\rho)) + v\, \partial_x(v + p(\rho)) = 0$. Discontinuous solutions are weak solutions in the conservative variables $(\rho, y)$.

## Sources

- [M. Di Francesco, S. Fagioli, and M. D. Rosini, Many particle approximation of the Aw–Rascle–Zhang second order model for vehicular traffic, *Math. Biosci. Eng.* 14 (2017), 127–141](https://doi.org/10.3934/mbe.2017009), eqs. (1) and (5) (numbering of arXiv:1511.02700v3).
- [A. Aw and M. Rascle, Resurrection of "second order" models of traffic flow, *SIAM J. Appl. Math.* 60 (2000), 916–938](https://doi.org/10.1137/S0036139997332099), Section 2.1, eqs. (2.1)–(2.3) and (2.10).
