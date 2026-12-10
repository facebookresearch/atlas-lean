# Greedy targeted bait allocation minimizes R0

This page concerns placing a fixed number of paratransgenic sugar baits near humans of different attractiveness to mosquitoes, with a cap on the number of baits each class of humans can receive. It asks which allocation of the baits makes the reproduction number $R_0$ as small as possible.

**Model.** Humans ($N$ in total, SIS with recovery rate $\mu$) and mosquitoes ($M = mN$, birth = death rate $\delta$) interact through bites at rate $a$; a fraction $p$ of a mosquito's meals are blood meals and $q = 1 - p$ sugar meals, and $Nx$ sugar baits carry genetically modified bacteria. A bait meal removes a susceptible or exposed mosquito with probability $\gamma$; removed mosquitoes revert to susceptible at rate $\theta$. Infection probabilities per bite are $b$ (mosquito to human) and $c$ (human to mosquito), and the extrinsic incubation period is a fixed delay $\tau$. Humans fall into classes $i = 1, \dots, T$; class $i$ has $N_i$ humans, a fraction $P(i) = N_i/N$, each with attractiveness $k_i$, and $\bar k = \sum_ik_iP(i)$ and $\hat k = \sum_ik_i^2P(i)$ are the first and second moments of attractiveness. Targeted baits: $B_i\ge0$ baits are placed near class $i$, at most $C_i\ge0$ of them, and a bait near class $i$ attracts mosquitoes with weight $qk_i$. With $y = \sum_ik_iB_i/N$, the reproduction number is

$$R_0 = \frac{a^2bcm\,p^2\hat k\,(1 - r_{df})\,e^{-\zeta\tau}}{\delta\mu\,(p\bar k + qy)^2}, \qquad \zeta = \delta + \frac{a\gamma qy}{p\bar k + qy}, \qquad r_{df} = \frac{a\gamma qy}{(p\bar k + qy)(\delta + \theta) + a\gamma qy}.$$

The greedy allocation gives $C_i$ baits to the class with the largest $k_i$, then $C_j$ baits to the class with the next largest $k_j$, and so on until the $Nx$ baits are used up.

**Theorem.** Assume $0 < p < 1$ (so both blood and sugar meals occur), $a, b, c, m, \delta, \mu > 0$, every $k_i > 0$, and $\gamma, \theta, \tau \ge 0$. Let the attractiveness values be distinct, $k_i \ne k_j$ for $i \ne j$. If $B_i\le C_i$ baits placed near class $i$ inherit attractiveness $k_i$ and $\sum_iB_i = Nx < \sum_iC_i$, then $R_0$ is strictly decreasing in $y = \sum_ik_iB_i/N$, and the unique allocation minimizing $R_0$ fills the classes greedily in decreasing order of $k_i$ up to their caps.

## Expansion

For targeted baits, $R_0$ depends on the allocation only through $y$, so minimizing $R_0$ is a linear program in $B_i$ maximizing $\sum_ik_iB_i$ under box and budget constraints, solved by the greedy rule. The assumptions on the parameters keep the prefactor $a^2bcmp^2\hat k/(\delta\mu)$ positive and make $q > 0$, so the factor $1/(p\bar k + qy)^2$ falls strictly as $y$ grows while $1 - r_{df}$ and $e^{-\zeta\tau}$ do not grow. At $p = 1$ there are no sugar meals, $R_0$ does not depend on $y$, and every feasible allocation is a minimizer.

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 3.3, Theorem 3. <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; the locator above refers to the arXiv version.
