# R0 threshold of the homogeneous bait model

This page concerns the Ross–Macdonald malaria model with paratransgenic sugar baits when all humans attract mosquitoes equally. It asks for which values of the reproduction number $R_0$ the disease-free state is the only equilibrium and is stable, what the endemic equilibrium is, and what $R_0$ becomes without baits.

**Model.** Humans ($N$, SIS: susceptible $S_h$, infected $I_h$, recovery rate $\mu$) and mosquitoes ($M = mN$, birth = death rate $\delta$) interact through bites at rate $a$; a fraction $p$ of a mosquito's meals are blood meals and $q = 1 - p$ sugar meals, and $B = xN$ sugar baits carry genetically modified bacteria. A mosquito chooses a human with weight $p$ and a bait with weight $qx$ per human, so blood meals occur at rate $ap/(p + qx)$ per human and bait meals at rate $aqx/(p + qx)$. A bait meal removes a susceptible or exposed mosquito (gametocytes in the midgut, sporozoites not yet in the salivary glands) with probability $\gamma$; removed mosquitoes revert to susceptible at rate $\theta$. Infection probabilities per bite are $b$ (mosquito to human) and $c$ (human to mosquito), and the extrinsic incubation period is a fixed delay $\tau$, survived without death or bacterial removal with probability $e^{-\Lambda\tau}$, $\Lambda = \delta + \frac{a\gamma qx}{p + qx}$. Let $I_m$ and $R_m$ be the numbers of infectious and removed mosquitoes, and let $i_h = I_h/N$, $i_m = I_m/M$ and $r_m = R_m/M$ be the proportions of infected humans, infectious mosquitoes and removed mosquitoes; susceptible and exposed mosquitoes together form the fraction $1 - i_m - r_m$. The delay system is

$$\dot i_h = -\mu i_h + \frac{abmp\,(1 - i_h)\,i_m}{p + qx},$$

$$\dot i_m = \frac{acp\,\bigl(1 - i_m(t-\tau) - r_m(t-\tau)\bigr)\,i_h(t-\tau)\,e^{-\Lambda\tau}}{p + qx} - \delta i_m,$$

$$\dot r_m = \frac{a\gamma qx}{p + qx}\,(1 - i_m - r_m) - (\theta + \delta)\,r_m.$$

Let

$$r_{df} = \frac{a\gamma qx}{(p + qx)(\delta + \theta) + a\gamma qx}$$

be the disease-free proportion of removed mosquitoes,

$$R_0 = \frac{a^2bcm\,p^2\,(1 - r_{df})\,e^{-\Lambda\tau}}{\delta\mu\,(p + qx)^2},$$

and let

$$i_m^\ast = \frac{(R_0 - 1)(p+qx)^2\mu\delta}{abmp\,(1 - r_{df})\left(\delta(p+qx) + acp\,e^{-\Lambda\tau} + \delta a\gamma qx/(\delta + \theta)\right)}$$

be the endemic proportion of infected mosquitoes.

**Theorem.** If $R_0\le1$, the delay system has a unique equilibrium, the disease-free state $(i_h,i_m,r_m) = (0,0,r_{df})$, and it is stable. If $R_0 > 1$ there is also an endemic equilibrium $(i_h^\ast, i_m^\ast, r_m^\ast)$ with
$$i_h^\ast = \frac{(R_0 - 1)\delta\mu(p+qx)^2}{(1 - r_{df})\,acp\,e^{-\Lambda\tau}\,(abmp + \mu(p+qx))}, \qquad r_m^\ast = r_{df}(1 - i_m^\ast),$$
where $i_m^\ast$ is the endemic proportion of infected mosquitoes defined above, and the disease-free state is unstable. Without baits ($x = 0$), $R_0$ reduces to the Ross–Macdonald number $a^2bcm\,e^{-\delta\tau}/(\mu\delta)$.

## Expansion

Baits act on transmission twice: they divert bites ($p^2/(p+qx)^2$, one factor for each direction of transmission), and they remove mosquitoes both before infection (the factor $1 - r_{df}$) and during incubation (the extra hazard in $\Lambda$). Because removed mosquitoes slow the growth of infectious ones, $\partial\dot I_m/\partial R_m\le0$ and the delay system is not cooperative, so the delay cannot be dropped in the linear analysis; instead the characteristic equation $F(\lambda,\tau) = \lambda^2 + \lambda(\delta + \mu) + \delta\mu - R_0e^{-\lambda\tau}\delta\mu = 0$ at the disease-free state is shown to have only roots with negative real part when $R_0 < 1$ (and a zero root with the others stable at $R_0 = 1$), and a positive real root when $R_0 > 1$. Bait removal acts on susceptible and exposed mosquitoes, the fraction $1 - i_m - r_m$, so $\dot r_m = 0$ gives $r_m = r_{df}(1 - i_m)$, which is the third coordinate of the endemic equilibrium.

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 3.1, Theorem 1. <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; the locator above refers to the arXiv version.
