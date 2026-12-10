# Uniform persistence in the boosted SIRS model

This page asks whether the infection persists in the SIRS model with immune boosting and delays when the basic reproduction number $\mathcal R_0$ exceeds one. In other words, it asks whether the infective fraction stays bounded away from zero in the long run.

**Model.** In a normalized population ($S + I + R = 1$, with $S$, $I$, $R$ the fractions of susceptible, infective and immune hosts) with equal birth and death rate $d>0$, susceptibles are infected at rate $\beta I$ ($\beta>0$), infectives recover at rate $\gamma > 0$, immunity lasts $\tau > 0$, and an immune host exposed to infection at rate $\nu\beta I$ ($\nu\ge0$ the boosting strength) has its immunity fully restored for another $\tau$. Hosts losing immunity at time $t$ either recovered at $t-\tau$ or were boosted at $t-\tau$, and were neither boosted nor dead since, which gives

$$S'(t) = d(1 - S(t)) - \beta I(t)S(t) + I(t-\tau)\big(\gamma + \nu\beta(1 - S(t-\tau) - I(t-\tau))\big)\exp\Big(-d\tau - \nu\beta\int_{-\tau}^0I(t+u)\,du\Big),$$

$$I'(t) = \beta I(t)S(t) - (\gamma + d)I(t),$$

with nonnegative initial functions on $[-\tau,0]$ satisfying $S + I\le1$. The source's standing assumption is $d\ge0$, but its proof of Theorem 4.2 uses $d>0$; the page therefore assumes $d>0$. The basic reproduction number is

$$\mathcal R_0 = \frac{\beta}{d + \gamma}.$$

**Admissible histories.** An initial history is a continuous $\phi=(\phi_1,\phi_2):[-\tau,0]\to[0,1]^2$, with $\phi_1$ the past of $S$ and $\phi_2$ the past of $I$. Let $\tilde\Omega$ be the set of histories with

$$1-\phi_1(0)-\phi_2(0)\ge\int_{-\tau}^0\big(\gamma+\nu\beta(1-\phi_1(u)-\phi_2(u))\big)\phi_2(u)\,e^{-\int_u^0(d+\nu\beta\phi_2(z))\,dz}\,du,$$

that is, the current immune fraction $R(0)$ is at least the fraction of hosts who recovered or were boosted during the past immunity window and are still immune. Solutions are taken with initial history in $\tilde\Omega$. Here "$I>0$ initially" means $I(0)>0$.

**Theorem.** Let $\mathcal R_0>1$ and consider solutions with initial history in $\tilde\Omega$. Then the disease is uniformly persistent: there is $\delta > 0$ with $\liminf_{t\to\infty}I(t)\ge\delta$ for every solution with $I > 0$ initially.

## Expansion

Persistence follows from the general theory of uniform persistence for semiflows, using that the disease-free set repels when $\mathcal R_0 > 1$.

## Sources

- Maria Vittoria Barbarossa, Monika Polner, Gergely Röst, "Stability switches induced by immune system boosting in an SIRS model with discrete and distributed delays", arXiv (2016). Theorem 4.2 (Section 4). <https://doi.org/10.48550/arXiv.1606.03962>. Published version: SIAM Journal on Applied Mathematics 77(3) (2017), 905–923, <https://doi.org/10.1137/16m1077234>; the locator above refers to the arXiv version.
