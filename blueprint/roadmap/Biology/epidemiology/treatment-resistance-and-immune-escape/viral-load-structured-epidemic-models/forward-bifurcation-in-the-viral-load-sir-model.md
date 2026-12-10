# Forward bifurcation in the viral-load SIR model

This page concerns the bifurcation that an SIR model with viral load-dependent transmission undergoes at its disease-free equilibrium when the basic reproduction number crosses one, and the direction of that bifurcation.

**Model.** Infectious individuals carry a viral load $v \in [0,1]$ and pass through a phase $I_1$ of increasing load and a phase $I_2$ of decreasing load. Writing $\rho_j$ for the density of compartment $j$ and $n_j$ for its viral-load momentum (density times mean viral load), and taking the transmission rate linear in the infector's viral load, the kinetic description closes exactly into

$$\begin{aligned}
\dot\rho_S &= b - \beta\rho_S(n_{I_1} + n_{I_2}) - \mu\rho_S,\\
\dot\rho_{I_1} &= \beta\rho_S(n_{I_1} + n_{I_2}) - \lambda\gamma\nu_1\rho_{I_1} - \mu\rho_{I_1},\\
\dot\rho_{I_2} &= \lambda\gamma\nu_1\rho_{I_1} - \lambda\gamma\nu_2\rho_{I_2} - \mu\rho_{I_2},\\
\dot n_{I_1} &= \beta v_0\rho_S(n_{I_1} + n_{I_2}) + \lambda\gamma\nu_1(1-\nu_1)\rho_{I_1} - \lambda\gamma\nu_1(2-\nu_1)n_{I_1} - \mu n_{I_1},\\
\dot n_{I_2} &= \lambda\gamma\nu_1^2\rho_{I_1} + \lambda\gamma\nu_1(1-\nu_1)n_{I_1} - \lambda\gamma\nu_2(2-\nu_2)n_{I_2} - \mu n_{I_2},
\end{aligned}$$

with birth and death rate $b, \mu > 0$, transmission coefficient $\beta > 0$, viral load $v_0$ of newly infected individuals, rate $\lambda\gamma > 0$ of viral-load updates and $\nu_1, \nu_2 \in (0,1)$ shaping the within-host viral-load kinetics. The region $\{0 < \rho_S + \rho_{I_1} + \rho_{I_2} \le b/\mu,\ n_{I_j} \le \rho_{I_j}\}$ is positively invariant, and the disease-free equilibrium is $\mathrm{DFE} = (b/\mu, 0, 0, 0, 0)$. An endemic equilibrium is an equilibrium with $\rho_{I_1} + \rho_{I_2} > 0$.

**Reproduction number.** With $a = \lambda\gamma$, the basic reproduction number of the model is

$$\mathcal R_0 = \frac{\beta b}{\mu}\cdot\frac{a\nu_1\big(a\nu_1(1-\nu_2)^2 + a\nu_2(2-\nu_2) + \mu\big) + v_0(a\nu_1 + \mu)\big(a\nu_1(1-\nu_1) + a\nu_2(2-\nu_2) + \mu\big)}{(a\nu_1 + \mu)\big(a\nu_1(2-\nu_1) + \mu\big)\big(a\nu_2(2-\nu_2) + \mu\big)}.$$

**Center-manifold coefficients.** Take the transmission coefficient $\beta$ as bifurcation parameter and let $\bar\beta$ be its critical value, the value at which $\mathcal R_0 = 1$. Write $x = (\rho_S, \rho_{I_1}, \rho_{I_2}, n_{I_1}, n_{I_2})$ for the state vector, $F = (F_1, \dots, F_5)$ for the right-hand side of the system, and $z$ and $w$ for the left and right eigenvectors of the zero eigenvalue of the Jacobian at the DFE and $\beta = \bar\beta$. For small $u$, the dynamics on the center manifold have the normal form $\dot u = A u^2 + B\beta u$, where

$$A = \frac12\sum_{k,i,j=1}^{5} z_k w_i w_j \frac{\partial^2 F_k}{\partial x_i \partial x_j}(\mathrm{DFE}, \bar\beta), \qquad B = \sum_{k,i=1}^{5} z_k w_i \frac{\partial^2 F_k}{\partial x_i \partial \beta}(\mathrm{DFE}, \bar\beta).$$

**Theorem.** The system undergoes a forward (transcritical) bifurcation at $\mathcal R_0 = 1$: the center-manifold coefficients satisfy $A < 0 < B$, so a locally stable endemic equilibrium emerges for $\mathcal R_0$ slightly above $1$.

## Sources

- R. Della Marca, N. Loy, A. Tosin, "An SIR model with viral load-dependent transmission", Journal of Mathematical Biology 86(4) (2023) 61, Theorem 3, <https://doi.org/10.1007/s00285-023-01901-z>, PMCID PMC10042434.
