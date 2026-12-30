# Well-posedness of the boosted SIRS delay model

This page asks whether the SIRS model with waning immunity, immune boosting and delays is well posed. It asks whether solutions exist for all time and are unique, and which initial histories keep the susceptible, infective and immune fractions nonnegative.

**Model.** In a normalized population ($S + I + R = 1$, with $S$, $I$, $R$ the fractions of susceptible, infective and immune hosts) with equal birth and death rate $d>0$, susceptibles are infected at rate $\beta I$ ($\beta>0$), infectives recover at rate $\gamma > 0$, immunity lasts $\tau > 0$, and an immune host exposed to infection at rate $\nu\beta I$ ($\nu\ge0$ the boosting strength) has its immunity fully restored for another $\tau$. Hosts losing immunity at time $t$ either recovered at $t-\tau$ or were boosted at $t-\tau$, and were neither boosted nor dead since, which gives

$$S'(t) = d(1 - S(t)) - \beta I(t)S(t) + I(t-\tau)\big(\gamma + \nu\beta(1 - S(t-\tau) - I(t-\tau))\big)\exp\Big(-d\tau - \nu\beta\int_{-\tau}^0I(t+u)\,du\Big),$$

$$I'(t) = \beta I(t)S(t) - (\gamma + d)I(t),$$

with nonnegative initial functions on $[-\tau,0]$ satisfying $S + I\le1$.

**Admissible histories.** An initial history is a continuous $\phi=(\phi_1,\phi_2):[-\tau,0]\to[0,1]^2$, with $\phi_1$ the past of $S$ and $\phi_2$ the past of $I$. Let $\tilde\Omega$ be the set of histories with

$$1-\phi_1(0)-\phi_2(0)\ge\int_{-\tau}^0\big(\gamma+\nu\beta(1-\phi_1(u)-\phi_2(u))\big)\phi_2(u)\,e^{-\int_u^0(d+\nu\beta\phi_2(z))\,dz}\,du,$$

that is, the current immune fraction $R(0)$ is at least the fraction of hosts who recovered or were boosted during the past immunity window $[-\tau,0]$ and are still immune. A set of histories is forward invariant if every solution whose initial history lies in it has its history segment $\theta\mapsto(S(t+\theta),I(t+\theta))$, $\theta\in[-\tau,0]$, in it for all $t\ge0$.

**Theorem.** The system has a unique global solution, and an explicit subset of initial histories (those consistent with $R\ge0$ along the past immunity window) is forward invariant, so $S, I, R\ge0$. This subset is $\tilde\Omega$.

## Sources

- Maria Vittoria Barbarossa, Monika Polner, Gergely Röst, "Stability switches induced by immune system boosting in an SIRS model with discrete and distributed delays", arXiv (2016). Section 2 (model), Theorem 3.1 (Section 3). <https://doi.org/10.48550/arXiv.1606.03962>. Published version: SIAM Journal on Applied Mathematics 77(3) (2017), 905–923, <https://doi.org/10.1137/16m1077234>; the locator above refers to the arXiv version.
