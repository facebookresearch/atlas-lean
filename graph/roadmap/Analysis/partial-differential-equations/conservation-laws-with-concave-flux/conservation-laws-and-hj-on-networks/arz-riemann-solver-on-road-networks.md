# Riemann solvers for the Aw–Rascle–Zhang system on road networks

For the Aw–Rascle–Zhang system on a road network, conservation of cars, drivers' preferences and flux maximization do not determine the traces on the outgoing roads; each of three additional rules gives a Riemann solver and Cauchy solutions global in time but local in space.

Consider a junction with $m_1$ incoming roads $(-\infty, 0)$ and $m_2$ outgoing roads $(0, +\infty)$, each carrying the Aw–Rascle–Zhang system with pressure $p(\rho) = \rho^\gamma$, $\gamma > 0$, written for the density $\rho_j$ and the generalized momentum $y_j = \rho_j v_j + \rho_j^{\gamma+1}$ as

$$
\partial_t \rho_j + \partial_x\bigl(y_j - \rho_j^{\gamma+1}\bigr) = 0, \qquad \partial_t y_j + \partial_x\!\left(\frac{y_j^2}{\rho_j} - y_j\, \rho_j^\gamma\right) = 0.
$$

As for the LWR model, impose at the junction the conservation of the number of cars, the preferences of drivers through a distribution matrix, and the maximization of the flux through the junction. The node covers the following results.

1. (**Underdetermination.**) These conditions "are not sufficient to isolate a unique solution on the outgoing roads".
2. (**Additional rules.**) Each of the three additional rules (minimization of the density, maximization of the speed of cars, minimization of the total variation of the solution) defines a Riemann solver at the junction, and the corresponding Cauchy problem admits a solution "defined globally in time, but locally in space".

## Depends on

- [Aw–Rascle–Zhang second-order traffic system](../macroscopic-traffic-flow-pdes/aw-rascle-zhang-second-order-traffic-system.md)
- [Riemann solution and invariant region for the Aw–Rascle–Zhang system](../macroscopic-traffic-flow-pdes/arz-riemann-problem-and-invariant-region.md)
- [Riemann solver at a node of a network](garavello-piccoli-riemann-solver-at-junction.md)

## Proof depends on

- [Aw–Rascle–Zhang second-order traffic system](../macroscopic-traffic-flow-pdes/aw-rascle-zhang-second-order-traffic-system.md)
- [Riemann solution and invariant region for the Aw–Rascle–Zhang system](../macroscopic-traffic-flow-pdes/arz-riemann-problem-and-invariant-region.md)
- [Riemann solver at a node of a network](garavello-piccoli-riemann-solver-at-junction.md)

## Expansion

A full expansion splits this node into: (1) the three Riemann solvers at a junction for the Aw–Rascle–Zhang system, one for each additional rule, with their existence and uniqueness; (2) the existence of solutions to the Cauchy problem, global in time and local in space, for each solver; (3) the coupling conditions obtained by homogenization of the Lagrangian marker on the outgoing roads, a different approach that uses the transport form $y_t + v\, y_x = 0$ of the second equation.

## Sources

- [A. Bressan, S. Čanić, M. Garavello, M. Herty, and B. Piccoli, Flows on networks: recent results and perspectives, *EMS Surv. Math. Sci.* 1 (2014), 47–111](https://doi.org/10.4171/EMSS/2), Section 3.1 (eq. (16) and the discussion of second-order models on networks, citing Garavello–Piccoli (2006) and Herty–Rascle (2006)).
- [M. Garavello and B. Piccoli, Traffic flow on a road network using the Aw–Rascle model, *Comm. Partial Differential Equations* 31 (2006), 243–275](https://doi.org/10.1080/03605300500358053) (the three additional rules and the corresponding existence results, as reported by Bressan et al., Section 3.1).
