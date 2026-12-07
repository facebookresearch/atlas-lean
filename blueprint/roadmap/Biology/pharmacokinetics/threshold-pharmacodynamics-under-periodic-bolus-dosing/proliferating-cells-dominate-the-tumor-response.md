# Proliferating cells dominate the tumor response

This page asks how the net growth rate of the proliferating cells governs every compartment of a transit-compartment tumor model under drug treatment, when the plasma drug concentration is held fixed.

**Model.** Proliferating tumor cells $x_1$ grow exponentially at rate $\beta_1 > 0$ (below the switch to linear growth) and are damaged by drug at rate $\gamma(u)$, the drug effect coefficient at plasma concentration $u(t)$. Damaged cells pass through a chain of transit compartments $x_2, \dots, x_n$ with rate $k_1 > 0$:

$$\dot x_1 = \beta_1 x_1 - \gamma(u)\, x_1, \qquad \dot x_2 = \gamma(u) x_1 - k_1 x_2, \qquad \dot x_j = k_1 (x_{j-1} - x_j), \ j = 3, \dots, n.$$

The concentration $u$ is frozen when it is held constant in time, so the system is linear with constant coefficients. The net proliferation rate of $x_1$ is $\beta_1 - \gamma(u)$.

**Theorem.** For frozen $u$, the linear system has a lower-triangular matrix with eigenvalues $\beta_1 - \gamma(u), -k_1, \dots, -k_1$. Hence all compartments decay when $\gamma(u) > \beta_1$ and the tumor grows exponentially when $\gamma(u) < \beta_1$: the sign of the net proliferation rate of $x_1$ decides the response of the whole tumor.

## Sources

- X. Li, L. Qian, M. L. Bittner, E. R. Dougherty, "A Systems Biology Approach in Therapeutic Response Study for Different Dosing Regimens: a Modeling Study of Drug Effects on Tumor Growth using Hybrid Systems", Cancer Informatics 11 (2012) 41, Theorem 1 and its proof in Appendix A, <https://doi.org/10.4137/cin.s8185>, PMCID PMC3298374.
