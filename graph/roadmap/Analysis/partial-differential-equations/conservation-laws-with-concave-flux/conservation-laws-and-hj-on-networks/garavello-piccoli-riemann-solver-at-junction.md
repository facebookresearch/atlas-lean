# Riemann solver at a node of a network

A Riemann solver at a node of a network maps constant data on the $n$ roads to boundary values that satisfy the nodal condition, are joined to the data by waves of positive speed, and are left unchanged when the solver is applied again.

Consider a node $J$ joining $n$ roads, each modeled by the half-line $(0, +\infty)$ with the node at $x = 0$ (in traffic, an incoming road $(-\infty, 0)$ is brought to this form by $x \mapsto -x$). On road $j$ the density $u_j \in [0, 1]$ obeys $\partial_t u_j + \partial_x f_j(u_j) = 0$, where $f_j \in C^2([0, 1])$ satisfies $f_j(0) = f_j(1) = 0$ and is either strictly concave or strictly convex, and the roads are coupled through a nodal condition $\Psi\bigl(u_1(t, 0^+), \dots, u_n(t, 0^+)\bigr) = 0$. A **Riemann solver** at $J$ is a map

$$
\mathcal{R} : [0, 1]^n \to [0, 1]^n, \qquad (u_{1,0}, \dots, u_{n,0}) \mapsto (\bar{u}_1, \dots, \bar{u}_n),
$$

such that for every $(u_{1,0}, \dots, u_{n,0}) \in [0, 1]^n$:

1. $\Psi(\bar{u}_1, \dots, \bar{u}_n) = 0$;
2. for every $j$, the classical Riemann problem $\partial_t u + \partial_x f_j(u) = 0$ on $\mathbb{R}$, with $u(0, x) = \bar{u}_j$ for $x < 0$ and $u(0, x) = u_{j,0}$ for $x > 0$, is solved with waves of positive speed;
3. (**consistency**) $\mathcal{R}\bigl(\mathcal{R}(u_{1,0}, \dots, u_{n,0})\bigr) = \mathcal{R}(u_{1,0}, \dots, u_{n,0})$.

For a traffic junction with incoming roads $1, \dots, m_1$ and outgoing roads $m_1 + 1, \dots, m_1 + m_2$, the nodal condition is the conservation of cars, $\sum_{j=1}^{m_1} f(\rho_j(t, 0)) = \sum_{j=m_1+1}^{m_1+m_2} f(\rho_j(t, 0))$, written in the original coordinates.

## Depends on

- [Road network and weak solution at a junction](road-network-and-weak-entropy-solution-at-junction.md)
- [Riemann solution for the concave LWR conservation law](../macroscopic-traffic-flow-pdes/lwr-riemann-problem-shocks-and-rarefactions.md)

## Proof depends on

- [Road network and weak solution at a junction](road-network-and-weak-entropy-solution-at-junction.md)
- [Riemann solution for the concave LWR conservation law](../macroscopic-traffic-flow-pdes/lwr-riemann-problem-shocks-and-rarefactions.md)

## Sources

- [A. Bressan, S. Čanić, M. Garavello, M. Herty, and B. Piccoli, Flows on networks: recent results and perspectives, *EMS Surv. Math. Sci.* 1 (2014), 47–111](https://doi.org/10.4171/EMSS/2), Section 2 (eq. (4)), Section 2.1 (assumptions on $f_j$, Definition 2.3, Remark 2.4) and Section 3.1 (eqs. (12)–(13)).
