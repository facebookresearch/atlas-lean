# Global stability of the boosted SIS limit

This page concerns the limit of the SIRS model with immune boosting when immunity lasts no time ($\tau=0$). That limit is an SIS-type system of ordinary differential equations, and the page asks how its long-time behaviour depends on the basic reproduction number $\mathcal R_0$.

**Model.** In a normalized population ($S + I + R = 1$, with $S$, $I$, $R$ the fractions of susceptible, infective and immune hosts) with equal birth and death rate $d>0$, susceptibles are infected at rate $\beta I$ ($\beta>0$), infectives recover at rate $\gamma > 0$, immunity lasts $\tau > 0$, and an immune host exposed to infection at rate $\nu\beta I$ ($\nu\ge0$ the boosting strength) has its immunity fully restored for another $\tau$. Hosts losing immunity at time $t$ either recovered at $t-\tau$ or were boosted at $t-\tau$, and were neither boosted nor dead since, which gives

$$S'(t) = d(1 - S(t)) - \beta I(t)S(t) + I(t-\tau)\big(\gamma + \nu\beta(1 - S(t-\tau) - I(t-\tau))\big)\exp\Big(-d\tau - \nu\beta\int_{-\tau}^0I(t+u)\,du\Big),$$

$$I'(t) = \beta I(t)S(t) - (\gamma + d)I(t),$$

with nonnegative initial functions on $[-\tau,0]$ satisfying $S + I\le1$. The basic reproduction number of this system is

$$\mathcal R_0 = \frac{\beta}{d + \gamma}.$$

**No immunity, $\tau=0$.** With no immunity, hosts become susceptible again right after recovery. Setting $\tau=0$ gives the limiting SIS system

$$S' = d(1-S) - \beta IS + I\big(\gamma + \nu\beta(1-S-I)\big),\qquad I' = \beta IS - (\gamma+d)I,$$

on the triangle $\mathcal D=\{(S,I): S\ge0,\ I\ge0,\ S+I\le1\}$; for $\nu=0$ it is the standard SIS model. Its disease-free equilibrium is $(1,0)$, and an endemic equilibrium is an equilibrium $(S^\ast,I^\ast)$ with $I^\ast>0$. The disease-free line is $\mathcal D_0=\{(S,0): 0\le S\le1\}$. An equilibrium is globally asymptotically stable on a set when solutions starting near it stay near it and every solution starting in that set converges to it; the set is $\mathcal D$ for the disease-free equilibrium and $\mathcal D\setminus\mathcal D_0$ ("off the disease-free line") for the endemic one.

**Proposition.** The limiting SIS system has the same $\mathcal R_0$; the disease-free equilibrium is globally asymptotically stable if $\mathcal R_0\le1$, and the unique endemic equilibrium is globally asymptotically stable off the disease-free line if $\mathcal R_0 > 1$.

## Sources

- Maria Vittoria Barbarossa, Monika Polner, Gergely Röst, "Stability switches induced by immune system boosting in an SIRS model with discrete and distributed delays", arXiv (2016). Section 2 (model), Proposition 4 (Section 5). <https://doi.org/10.48550/arXiv.1606.03962>. Published version: SIAM Journal on Applied Mathematics 77(3) (2017), 905–923, <https://doi.org/10.1137/16m1077234>; the locator above refers to the arXiv version.
