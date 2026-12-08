# Sterile-male release threshold for elimination

This page asks how large the release of sterile males with a small residual fertility must be for the sterile insect technique to eliminate a wild mosquito population, and what happens to the wild population when the release is smaller than that.

**Model.** In the sterile insect technique (SIT), sterilized males are released at a constant total rate $\Lambda_{\mathrm{tot}}$, of which a fraction $\epsilon_F$ are accidentally released sterile females. Sterile males keep a residual fertility $\varepsilon \in [0,1)$. The wild mosquito population has aquatic stage $A$, males $M$ and fertilized females $F_{W,S}$. Here $\phi$ is the daily deposit of hatching eggs, $\gamma$ the transition rate from the aquatic to the adult stage, $\mu_{A,1}$ and $\mu_{A,2}$ the natural and the density-induced death rates of the aquatic stage, $r$ the sex ratio, and $\mu_M$, $\mu_S$ and $\mu_{M_S}$ the death rates of wild males, of females and of sterile males. With sterile males at their equilibrium level $M_S^* = (1-\epsilon_F)\Lambda_{\mathrm{tot}}/\mu_{M_S}$, the wild dynamics are

$$\dot A = \phi F_{W,S} - (\gamma + \mu_{A,1} + \mu_{A,2}A)A, \qquad \dot M = (1-r)\gamma A - \mu_M M, \qquad \dot F_{W,S} = \frac{M + \varepsilon M_S^*}{M + M_S^*}\, r\gamma A - \mu_S F_{W,S},$$

with basic offspring number $\mathcal N = r\gamma\phi/(\mu_S(\gamma+\mu_{A,1}))$ and $\mathcal Q = \mu_{A,2}\mu_M/((\gamma+\mu_{A,1})(1-r)\gamma)$. Throughout, $\mathcal N>1$.

The elimination equilibrium of the wild population is the state $A = M = F_{W,S} = 0$. A positive equilibrium is an equilibrium with $A$, $M$ and $F_{W,S}$ all positive. States and equilibria are compared componentwise in $(A, M, F_{W,S})$: the order interval below $E_1$ is the set of states with $(0,0,0) \le (A,M,F_{W,S}) < E_1$, and the region above $E_1$ is the set of states with $(A,M,F_{W,S}) > E_1$.

**Theorem.** Assume $\mathcal N\varepsilon < 1$ and set

$$\Lambda_M^{\mathrm{crit}} = \frac{\mu_{M_S}}{\mathcal Q}\Bigl(\sqrt{\mathcal N(1-\varepsilon)} - \sqrt{1 - \mathcal N\varepsilon}\Bigr)^2 .$$

If $(1-\epsilon_F)\Lambda_{\mathrm{tot}} > \Lambda_M^{\mathrm{crit}}$, the elimination equilibrium of the wild population is globally asymptotically stable. If $0 < (1-\epsilon_F)\Lambda_{\mathrm{tot}} < \Lambda_M^{\mathrm{crit}}$, there are two positive equilibria $E_1 < E_2$ and the system is bistable: the order interval below $E_1$ lies in the basin of elimination and the region above $E_1$ in the basin of $E_2$.

## Expansion

Equilibria with $A \ne 0$ satisfy $\frac{\phi r\gamma}{\mu_S}\frac{M + \varepsilon M_S^*}{M + M_S^*} = \gamma + \mu_{A,1} + \mu_{A,2}A$ with $M = (1-r)\gamma A/\mu_M$. This reduces to a quadratic in $A$ whose discriminant vanishes exactly at $M_S^* = \Lambda_M^{\mathrm{crit}}/\mu_{M_S}$. The system is cooperative, so monotone-systems theory turns the equilibrium structure into the stated basins.

## Sources

- Yves Dumont, Valaire Ivric Yatat-Djeumen, "About contamination by sterile females and residual male fertility on the effectiveness of the sterile insect technique", arXiv (2023). Section 2, Theorem 1, point 1, and Theorem 2, point 1. <https://doi.org/10.48550/arXiv.2310.13591>. Published version: Mathematical Biosciences 370 (2024), article 109165, <https://doi.org/10.1016/j.mbs.2024.109165>; locators above refer to the arXiv version.
