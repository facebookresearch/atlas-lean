# Local stability of AMR model equilibria

This page concerns a dimensionless model of susceptible and resistant bacteria, in which resistance spreads by mutation and by horizontal gene transfer under preventive measures. It asks when each of the model's three equilibria (clearance, resistant takeover and coexistence) is locally asymptotically stable, in terms of threshold quantities.

**Model.** In dimensionless form, with $x, y$ the densities of susceptible and resistant bacteria relative to the carrying capacity,

$$\dot x = \beta_sx\,[1 - (x+y)] - (\alpha + \gamma)x - (1-h_1)qx - (1-h_2)xy,$$

$$\dot y = \beta_ry\,[1 - (x+y)] + (1-h_1)qx + (1-h_2)xy - \gamma y.$$

Here $\beta_s \ge \beta_r$ are growth rates, so resistance carries no fitness advantage. The other symbols are as follows:

- $\alpha$ is the antibiotic killing rate of susceptible cells.
- $\gamma$ is immune clearance.
- $q$ is the mutation rate to resistance.
- The term $xy$ is horizontal gene transfer.
- $h_1, h_2\in[0,1]$ are the efficacies of measures reducing mutation and transfer. They are held constant here.

The triangle $\Omega = \{x,y\ge0,\ x+y\le1\}$ is a trapping region. Define

$$R_r = \frac{\beta_r}{\gamma}, \quad R_s = \frac{\beta_s}{\alpha + \gamma + q(1-h_1)}, \quad h_s = \frac{1-h_2}{\alpha + \gamma + q(1-h_1)}, \quad h_{r1} = \frac{1-h_1}{\gamma}, \quad h_{r2} = \frac{1-h_2}{\gamma}.$$

The model has three equilibria in $\Omega$:

- The bacteria-free state is $P_0 = (0,0)$.
- The resistant-only state is $P_1 = \big(0, \frac{R_r-1}{R_r}\big)$, present when $R_r > 1$.
- The coexistence state is $P^\ast = (x^\ast,y^\ast)$ with $x^\ast, y^\ast > 0$. For $R_s > 1$ and $0 < h_1, h_2 < 1$, it has $x^\ast = \frac{R_s - 1}{R_s} - \frac{R_s + h_s}{R_s}y^\ast$ and $y^\ast = \frac{a_1 + \sqrt{a_1^2 + 4a_2a_0}}{2a_2}$.

The coefficients in $y^\ast$ are $a_2 = h_{r2}(R_s + h_s) - h_sR_r$, $a_1 = h_{r2}(R_s - 1) - h_{r1}q(R_s + h_s) + R_r - R_s$ and $a_0 = h_{r1}q(R_s - 1)$. An equilibrium is locally asymptotically stable in $\Omega$ when every solution that starts in $\Omega$ close enough to it stays close to it and converges to it.

**Theorem.** Away from the boundary cases $R_s = 1$ and $R_r = 1$, $P_0$ is locally asymptotically stable in $\Omega$ iff $R_s < 1$ and $R_r < 1$; $P_1$ is locally asymptotically stable if $R_r > 1$ and $R_r > \frac{R_s + h_s}{1 + h_s}$; $P^\ast$ is locally asymptotically stable if $R_s > 1$, $0 < h_1, h_2 < 1$ and $R_r < \frac{R_s + h_s}{1 + h_s}$.

## Expansion

The Jacobian at $P_0$ is triangular, and its eigenvalues are proportional to $R_s - 1$ and $R_r - 1$. So when neither threshold equals 1, $P_0$ is stable when both are below 1 and unstable when either is above 1. At $P_1$, the eigenvalue in the $x$-direction is the invasion rate of susceptibles into the resistant-only state. It is proportional to $R_s(1 - y_1) - 1 - h_sy_1$ with $y_1 = 1 - 1/R_r$, and it is negative exactly when $R_r > (R_s + h_s)/(1 + h_s)$. When this quantity changes sign, a transcritical exchange creates $P^\ast$.

## Sources

- Alissen Peterson, Jhoana P. Romero-Leiton, Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri, "Assessing the impact of mutations and horizontal gene transfer on the AMR control: a mathematical model", arXiv (2023). Theorem 3, Section 3.2. <https://doi.org/10.48550/arXiv.2302.02280>. Published version: Computational and Applied Mathematics 44(2) (2025), article 82, <https://doi.org/10.1007/s40314-024-03043-4>; the locator refers to the arXiv version.
