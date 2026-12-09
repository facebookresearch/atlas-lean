# Disease-free threshold in the boosted SIRS model

This page asks when the infection dies out in the SIRS model with immune boosting and delays. It concerns the equilibria and the long-time behaviour of solutions when the basic reproduction number $\mathcal R_0$ is at most one.

**Model.** In a normalized population ($S + I + R = 1$, with $S$, $I$, $R$ the fractions of susceptible, infective and immune hosts) with equal birth and death rate $d>0$, susceptibles are infected at rate $\beta I$ ($\beta>0$), infectives recover at rate $\gamma > 0$, immunity lasts $\tau > 0$, and an immune host exposed to infection at rate $\nu\beta I$ ($\nu\ge0$ the boosting strength) has its immunity fully restored for another $\tau$. Hosts losing immunity at time $t$ either recovered at $t-\tau$ or were boosted at $t-\tau$, and were neither boosted nor dead since, which gives

$$S'(t) = d(1 - S(t)) - \beta I(t)S(t) + I(t-\tau)\big(\gamma + \nu\beta(1 - S(t-\tau) - I(t-\tau))\big)\exp\Big(-d\tau - \nu\beta\int_{-\tau}^0I(t+u)\,du\Big),$$

$$I'(t) = \beta I(t)S(t) - (\gamma + d)I(t),$$

with nonnegative initial functions on $[-\tau,0]$ satisfying $S + I\le1$. The source's standing assumption is $d\ge0$, but its proof of Theorem 4.1(iii) uses $\delta:=\max\{\varepsilon,\beta\varepsilon/d\}$, and at $d=0$ every $(S^\ast,0)$ is an equilibrium, so the result fails; the page therefore assumes $d>0$. The basic reproduction number is

$$\mathcal R_0 = \frac{\beta}{d + \gamma}.$$

**Admissible histories.** An initial history is a continuous $\phi=(\phi_1,\phi_2):[-\tau,0]\to[0,1]^2$, with $\phi_1$ the past of $S$ and $\phi_2$ the past of $I$. Let $\tilde\Omega$ be the set of histories with

$$1-\phi_1(0)-\phi_2(0)\ge\int_{-\tau}^0\big(\gamma+\nu\beta(1-\phi_1(u)-\phi_2(u))\big)\phi_2(u)\,e^{-\int_u^0(d+\nu\beta\phi_2(z))\,dz}\,du,$$

that is, the current immune fraction $R(0)$ is at least the fraction of hosts who recovered or were boosted during the past immunity window and are still immune. Solutions starting in $\tilde\Omega$ stay in it.

**Equilibria.** An equilibrium is a constant solution $(S^\ast,I^\ast)$, and the disease-free equilibrium is $(1,0)$. An equilibrium is globally asymptotically stable on $\tilde\Omega$ when solutions starting near it stay near it and every solution with initial history in $\tilde\Omega$ converges to it.

**Theorem.** Let $\tilde\Omega$ be the set of admissible histories above. If $\mathcal R_0\le1$, the disease-free equilibrium $(1,0)$ is the only equilibrium and is globally asymptotically stable on that set.

## Expansion

For $\mathcal R_0\le1$, $I' \le (\beta - \gamma - d)I \le 0$ since $S\le1$, and a LaSalle-type argument for the delay system yields global convergence.

## Sources

- Maria Vittoria Barbarossa, Monika Polner, Gergely Röst, "Stability switches induced by immune system boosting in an SIRS model with discrete and distributed delays", arXiv (2016). Theorem 4.1 (Section 4). <https://doi.org/10.48550/arXiv.1606.03962>. Published version: SIAM Journal on Applied Mathematics 77(3) (2017), 905–923, <https://doi.org/10.1137/16m1077234>; the locator above refers to the arXiv version.
