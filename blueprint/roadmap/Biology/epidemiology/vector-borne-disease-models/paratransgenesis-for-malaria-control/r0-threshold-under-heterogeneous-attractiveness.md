# R0 threshold under heterogeneous attractiveness

This page concerns the Ross–Macdonald malaria model with paratransgenic sugar baits when humans differ in how strongly they attract mosquitoes. It asks when the disease-free state of the resulting delay system is stable, and what any other equilibrium of that system looks like.

**Model.** Humans ($N$ in total, SIS with recovery rate $\mu$) and mosquitoes ($M = mN$, birth = death rate $\delta$) interact through bites at rate $a$; a fraction $p$ of a mosquito's meals are blood meals and $q = 1 - p$ sugar meals, and $B = xN$ sugar baits carry genetically modified bacteria. A bait meal removes a susceptible or exposed mosquito (gametocytes in the midgut, sporozoites not yet in the salivary glands) with probability $\gamma$; removed mosquitoes revert to susceptible at rate $\theta$. Infection probabilities per bite are $b$ (mosquito to human) and $c$ (human to mosquito), and the extrinsic incubation period is a fixed delay $\tau$. Humans fall into classes $i = 1, \dots, T$; class $i$ has $N_i$ humans, a fraction $P(i) = N_i/N$, each with attractiveness $k_i$, so a mosquito bites class $i$ at rate $ak_ipN_i/(p\sum_jk_jN_j + qNx)$ and takes a bait meal at rate $aqNx/(p\sum_jk_jN_j + qNx)$. Let $\bar k = \sum_ik_iP(i)$ and $\hat k = \sum_ik_i^2P(i)$ be the first and second moments of attractiveness. Let $I_h^i$ be the number of infected humans in class $i$, $i_h^i = I_h^i/N_i$, $i_h = \sum_iI_h^i/N$ the proportion of infected humans, $i_m = I_m/M$ and $r_m = R_m/M$ the proportions of infectious ($I_m$) and removed ($R_m$) mosquitoes, and $\phi = \sum_ik_iI_h^i/N$. With $r_{df}$ and $\zeta$ as in the theorem, the delay system is

$$\dot i_h^i = \frac{abmk_ip\,(1 - i_h^i)\,i_m}{p\bar k + qx} - \mu i_h^i, \qquad \dot i_h = \frac{abmp\,(\bar k - \phi)\,i_m}{p\bar k + qx} - \mu i_h,$$

$$\dot i_m = \frac{acp\,\bigl(1 - i_m(t-\tau) - r_m(t-\tau)\bigr)\,e^{-\zeta\tau}\,\phi(t-\tau)}{p\bar k + qx} - \delta i_m,$$

$$\dot r_m = \frac{a\gamma qx}{p\bar k + qx}\,(1 - i_m - r_m) - (\delta + \theta)\,r_m, \qquad \dot\phi = \frac{abmp\,\bigl(\hat k - \sum_ik_i^2P(i)\,i_h^i\bigr)\,i_m}{p\bar k + qx} - \mu\phi,$$

and its disease-free state is $(i_h, i_m, r_m, \phi) = (0, 0, r_{df}, 0)$, with $i_h^i = 0$ for every class.

**Theorem.** If humans in class $i$ have attractiveness $k_i$ (first and second moments $\bar k$, $\hat k$), the disease-free state is stable iff the corresponding $R_0 = \frac{a^2bcm\,p^2\hat k(1 - r_{df})e^{-\zeta\tau}}{\delta\mu(\bar kp + qx)^2}\le1$, where $r_{df} = \frac{a\gamma qx}{(p\bar k + qx)(\delta + \theta) + a\gamma qx}$ and $\zeta = \delta + a\gamma qx/(p\bar k + qx)$ is the incubation-period hazard; any other equilibrium has $i_h, i_m > 0$.

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 3.2, Theorem 2. <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; the locator above refers to the arXiv version.
