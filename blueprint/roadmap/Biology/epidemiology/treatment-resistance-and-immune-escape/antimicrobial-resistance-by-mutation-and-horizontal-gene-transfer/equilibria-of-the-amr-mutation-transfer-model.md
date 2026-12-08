# Equilibria of the AMR mutation–transfer model

This page concerns the steady states of a dimensionless model of susceptible and resistant bacteria. In this model, resistance spreads by mutation and by horizontal gene transfer, and preventive measures reduce both. It asks which equilibria the model has in its biologically meaningful region, where they lie, and when each one exists.

**Model.** In dimensionless form, with $x, y$ the densities of susceptible and resistant bacteria relative to the carrying capacity,

$$\dot x = \beta_sx\,[1 - (x+y)] - (\alpha + \gamma)x - (1-h_1)qx - (1-h_2)xy,$$

$$\dot y = \beta_ry\,[1 - (x+y)] + (1-h_1)qx + (1-h_2)xy - \gamma y.$$

Here $\beta_s \ge \beta_r$ are growth rates, so resistance carries no fitness advantage. The other symbols are as follows:

- $\alpha$ is the antibiotic killing rate of susceptible cells.
- $\gamma$ is immune clearance.
- $q$ is the mutation rate to resistance.
- The term $xy$ is horizontal gene transfer.
- $h_1, h_2\in[0,1]$ are the efficacies of measures reducing mutation and transfer. They are held constant here.

The triangle $\Omega = \{x,y\ge0,\ x+y\le1\}$ is a trapping region, so solutions that start in $\Omega$ stay in $\Omega$. Define

$$R_r = \frac{\beta_r}{\gamma}, \quad R_s = \frac{\beta_s}{\alpha + \gamma + q(1-h_1)}, \quad h_s = \frac{1-h_2}{\alpha + \gamma + q(1-h_1)}, \quad h_{r1} = \frac{1-h_1}{\gamma}, \quad h_{r2} = \frac{1-h_2}{\gamma}.$$

An equilibrium is a point $(x,y)$ at which $\dot x = \dot y = 0$.

**Theorem.** The bacteria-free state $P_0 = (0,0)$ always exists; the resistant-only state $P_1 = \big(0, \frac{R_r-1}{R_r}\big)$ exists iff $R_r > 1$. A coexistence state $P^\ast = (x^\ast,y^\ast)$ requires $R_s > 1$; then $x^\ast = \frac{R_s - 1}{R_s} - \frac{R_s + h_s}{R_s}y^\ast$ and, for $0 < h_1, h_2 < 1$, $y^\ast$ is the unique positive root of $-a_2y^2 + a_1y + a_0 = 0$, namely $y^\ast = \frac{a_1 + \sqrt{a_1^2 + 4a_2a_0}}{2a_2}$ with $a_2 = h_{r2}(R_s + h_s) - h_sR_r$, $a_1 = h_{r2}(R_s - 1) - h_{r1}q(R_s + h_s) + R_r - R_s$ and $a_0 = h_{r1}q(R_s - 1)$; and $P^\ast\in\Omega$ exists if $R_s > 1$, $0 < h_1, h_2 < 1$ and $R_r(h_s + 1) < h_s + R_s$ (with analogous conditions when $h_1 = 1$ or $h_2 = 1$).

## Expansion

At an equilibrium with $x > 0$, the first equation gives the line $R_s(1 - x - y) = 1 + h_sy$. Substituting this line into the second equation gives the quadratic for $y$. Because $a_0 \ge 0$ and $a_2 > 0$ (from $\beta_s \ge \beta_r$ and $h_2 < 1$), the quadratic has exactly one positive root. Mutation and transfer feed $y$ from $x$, so no equilibrium has $x > 0 = y$.

## Sources

- Alissen Peterson, Jhoana P. Romero-Leiton, Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri, "Assessing the impact of mutations and horizontal gene transfer on the AMR control: a mathematical model", arXiv (2023). Theorem 2, Section 3.1. <https://doi.org/10.48550/arXiv.2302.02280>. Published version: Computational and Applied Mathematics 44(2) (2025), article 82, <https://doi.org/10.1007/s40314-024-03043-4>; the locator refers to the arXiv version.
