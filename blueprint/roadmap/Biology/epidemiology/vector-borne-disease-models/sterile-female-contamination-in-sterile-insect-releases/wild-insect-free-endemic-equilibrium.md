# Wild-insect-free endemic equilibrium

This page asks whether a virus can keep circulating after the wild mosquito population is gone, carried only by the sterile females that are accidentally released together with the sterile males in the sterile insect technique.

**Model.** In the sterile insect technique (SIT), sterilized males are released at a constant total rate $\Lambda_{\mathrm{tot}}$, of which a fraction $\epsilon_F$ are accidentally released sterile females. Sterile males keep a residual fertility $\varepsilon \in [0,1)$. The wild mosquito population has aquatic stage $A$, males $M$ and fertilized females $F_{W,S}$. Here $\phi$ is the daily deposit of hatching eggs, $\gamma$ the transition rate from the aquatic to the adult stage, $\mu_{A,1}$ and $\mu_{A,2}$ the natural and the density-induced death rates of the aquatic stage, $r$ the sex ratio, and $\mu_M$, $\mu_S$ and $\mu_{M_S}$ the death rates of wild males, of females and of sterile males. With sterile males at their equilibrium level $M_S^* = (1-\epsilon_F)\Lambda_{\mathrm{tot}}/\mu_{M_S}$, the wild dynamics are

$$\dot A = \phi F_{W,S} - (\gamma + \mu_{A,1} + \mu_{A,2}A)A, \qquad \dot M = (1-r)\gamma A - \mu_M M, \qquad \dot F_{W,S} = \frac{M + \varepsilon M_S^*}{M + M_S^*}\, r\gamma A - \mu_S F_{W,S},$$

with basic offspring number $\mathcal N = r\gamma\phi/(\mu_S(\gamma+\mu_{A,1}))$. Without SIT, if $\mathcal N > 1$ the wild equilibrium has aquatic density $A^* = (\gamma+\mu_{A,1})(\mathcal N - 1)/\mu_{A,2}$. Released sterile females do not reproduce, but they bite humans and can acquire and transmit the virus. Let $\mathcal R_0^2$ be the squared basic reproduction number of the virus with the wild vector at its SIT-free equilibrium. Throughout, $\mathcal N>1$.

In the full system, a constant human population is split into susceptible, infected and recovered humans, and wild and sterile females are each split into susceptible, exposed and infected females. The virus passes from infected females to susceptible humans and from infected humans to susceptible females by bites. A wild-insect-free equilibrium is an equilibrium of this system with $A = M = 0$ and no wild females in any state, while susceptible, exposed and infected sterile females are all present. Set

$$\Lambda_F^{\mathrm{crit}} := \frac{r\gamma A^*}{\mathcal R_0^2} = \frac{r\gamma(\gamma+\mu_{A,1})(\mathcal N - 1)}{\mu_{A,2}\,\mathcal R_0^2}.$$

**Theorem.** If $\epsilon_F\Lambda_{\mathrm{tot}} > \Lambda_F^{\mathrm{crit}}$, the system has a wild-insect-free equilibrium at which the virus persists in humans and in the released sterile females alone.

## Sources

- Yves Dumont, Valaire Ivric Yatat-Djeumen, "About contamination by sterile females and residual male fertility on the effectiveness of the sterile insect technique", arXiv (2023). Section 3, Proposition 1. <https://doi.org/10.48550/arXiv.2310.13591>. Published version: Mathematical Biosciences 370 (2024), article 109165, <https://doi.org/10.1016/j.mbs.2024.109165>; locators above refer to the arXiv version.
