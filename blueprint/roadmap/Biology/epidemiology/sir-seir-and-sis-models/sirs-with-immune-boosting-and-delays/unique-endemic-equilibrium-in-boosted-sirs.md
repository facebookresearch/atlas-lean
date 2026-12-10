# Unique endemic equilibrium in boosted SIRS

This page concerns the endemic equilibria of the SIRS model with immune boosting and delays, which are the constant states with infection present. It asks how many there are and where they lie when the basic reproduction number $\mathcal R_0$ exceeds one.

**Model.** In a normalized population ($S + I + R = 1$, with $S$, $I$, $R$ the fractions of susceptible, infective and immune hosts) with equal birth and death rate $d>0$, susceptibles are infected at rate $\beta I$ ($\beta>0$), infectives recover at rate $\gamma > 0$, immunity lasts $\tau > 0$, and an immune host exposed to infection at rate $\nu\beta I$ ($\nu\ge0$ the boosting strength) has its immunity fully restored for another $\tau$. Hosts losing immunity at time $t$ either recovered at $t-\tau$ or were boosted at $t-\tau$, and were neither boosted nor dead since, which gives

$$S'(t) = d(1 - S(t)) - \beta I(t)S(t) + I(t-\tau)\big(\gamma + \nu\beta(1 - S(t-\tau) - I(t-\tau))\big)\exp\Big(-d\tau - \nu\beta\int_{-\tau}^0I(t+u)\,du\Big),$$

$$I'(t) = \beta I(t)S(t) - (\gamma + d)I(t),$$

with nonnegative initial functions on $[-\tau,0]$ satisfying $S + I\le1$. The source's standing assumption is $d\ge0$, but its proof of Proposition 1 uses $d>0$; the page therefore assumes $d>0$. The basic reproduction number is

$$\mathcal R_0 = \frac{\beta}{d + \gamma}.$$

An equilibrium is a constant solution $(S^\ast,I^\ast)$, and an endemic equilibrium is an equilibrium with $I^\ast>0$.

**Proposition.** If $\mathcal R_0 > 1$, there is a unique endemic equilibrium $(1/\mathcal R_0, I^\ast)$ with $I^\ast > 0$.

## Expansion

Equilibria satisfy $\beta S^\ast = \gamma + d$, so $S^\ast = 1/\mathcal R_0$, and substituting into the $S$-equation gives a scalar equation for $I^\ast$ whose two sides (a line and a convex curve in $I^\ast$) meet exactly once in $(0,1]$ when $\mathcal R_0 > 1$.

## Sources

- Maria Vittoria Barbarossa, Monika Polner, Gergely Röst, "Stability switches induced by immune system boosting in an SIRS model with discrete and distributed delays", arXiv (2016). Proposition 1 (Section 4). <https://doi.org/10.48550/arXiv.1606.03962>. Published version: SIAM Journal on Applied Mathematics 77(3) (2017), 905–923, <https://doi.org/10.1137/16m1077234>; the locator above refers to the arXiv version.
