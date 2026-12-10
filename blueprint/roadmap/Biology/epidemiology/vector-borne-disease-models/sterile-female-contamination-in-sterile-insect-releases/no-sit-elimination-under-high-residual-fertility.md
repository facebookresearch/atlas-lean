# No SIT elimination under high residual fertility

This page asks whether releases of sterile males can still eliminate a wild mosquito population when the residual fertility of the sterile males is high compared with the inverse of the basic offspring number of the wild population.

**Model.** In the sterile insect technique (SIT), sterilized males are released at a constant total rate $\Lambda_{\mathrm{tot}}$, of which a fraction $\epsilon_F$ are accidentally released sterile females. Sterile males keep a residual fertility $\varepsilon \in [0,1)$. The wild mosquito population has aquatic stage $A$, males $M$ and fertilized females $F_{W,S}$. Here $\phi$ is the daily deposit of hatching eggs, $\gamma$ the transition rate from the aquatic to the adult stage, $\mu_{A,1}$ and $\mu_{A,2}$ the natural and the density-induced death rates of the aquatic stage, $r$ the sex ratio, and $\mu_M$, $\mu_S$ and $\mu_{M_S}$ the death rates of wild males, of females and of sterile males. With sterile males at their equilibrium level $M_S^* = (1-\epsilon_F)\Lambda_{\mathrm{tot}}/\mu_{M_S}$, the wild dynamics are

$$\dot A = \phi F_{W,S} - (\gamma + \mu_{A,1} + \mu_{A,2}A)A, \qquad \dot M = (1-r)\gamma A - \mu_M M, \qquad \dot F_{W,S} = \frac{M + \varepsilon M_S^*}{M + M_S^*}\, r\gamma A - \mu_S F_{W,S},$$

with basic offspring number $\mathcal N = r\gamma\phi/(\mu_S(\gamma+\mu_{A,1}))$. Throughout, $\mathcal N>1$.

The release rate of sterile males is $(1-\epsilon_F)\Lambda_{\mathrm{tot}}$, and "every release rate" means every value $(1-\epsilon_F)\Lambda_{\mathrm{tot}} > 0$. A positive wild equilibrium is an equilibrium with $A$, $M$ and $F_{W,S}$ all positive.

**Theorem.** If $\mathcal N\varepsilon > 1$, a unique positive wild equilibrium exists for every release rate, so sterile males alone cannot eliminate the population.

## Expansion

Equilibria with $A \ne 0$ satisfy $\frac{\phi r\gamma}{\mu_S}\frac{M + \varepsilon M_S^*}{M + M_S^*} = \gamma + \mu_{A,1} + \mu_{A,2}A$ with $M = (1-r)\gamma A/\mu_M$. This reduces to a quadratic in $A$.

## Sources

- Yves Dumont, Valaire Ivric Yatat-Djeumen, "About contamination by sterile females and residual male fertility on the effectiveness of the sterile insect technique", arXiv (2023). Section 2, Theorem 1, point 2. <https://doi.org/10.48550/arXiv.2310.13591>. Published version: Mathematical Biosciences 370 (2024), article 109165, <https://doi.org/10.1016/j.mbs.2024.109165>; locators above refer to the arXiv version.
