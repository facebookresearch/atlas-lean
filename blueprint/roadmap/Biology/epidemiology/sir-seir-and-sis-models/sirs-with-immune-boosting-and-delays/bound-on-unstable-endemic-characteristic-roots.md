# Bound on unstable endemic characteristic roots

This page concerns the characteristic equation of the SIRS model with immune boosting and delays, linearized at its endemic equilibrium. It asks where the roots in the right half plane can lie, which matters when following stability changes as the delay $\tau$ varies.

**Model.** In a normalized population ($S + I + R = 1$, with $S$, $I$, $R$ the fractions of susceptible, infective and immune hosts) with equal birth and death rate $d>0$, susceptibles are infected at rate $\beta I$ ($\beta>0$), infectives recover at rate $\gamma > 0$, immunity lasts $\tau > 0$, and an immune host exposed to infection at rate $\nu\beta I$ ($\nu\ge0$ the boosting strength) has its immunity fully restored for another $\tau$. Hosts losing immunity at time $t$ either recovered at $t-\tau$ or were boosted at $t-\tau$, and were neither boosted nor dead since, which gives

$$S'(t) = d(1 - S(t)) - \beta I(t)S(t) + I(t-\tau)\big(\gamma + \nu\beta(1 - S(t-\tau) - I(t-\tau))\big)\exp\Big(-d\tau - \nu\beta\int_{-\tau}^0I(t+u)\,du\Big),$$

$$I'(t) = \beta I(t)S(t) - (\gamma + d)I(t),$$

with nonnegative initial functions on $[-\tau,0]$ satisfying $S + I\le1$. The basic reproduction number is

$$\mathcal R_0 = \frac{\beta}{d + \gamma}.$$

**Linearization.** Let $\mathcal R_0>1$, and let $(1/\mathcal R_0,I^\ast)$ with $I^\ast>0$ be the endemic equilibrium, a constant solution with infection present. Write $S=1/\mathcal R_0+x$ and $I=I^\ast+y$, then linearize in $(x,y)$. A characteristic root is a $\lambda\in\mathbb C$ for which the linearized delay system has a solution $(x,y)=(x_0,y_0)e^{\lambda t}$ with $(x_0,y_0)\ne(0,0)$. For $\lambda\ne0$ this condition is the characteristic equation

$$P(\lambda)+Q(\lambda)e^{-\lambda\tau}=0,$$

$$P(\lambda)=\lambda^3+\lambda^2(d+\beta I^\ast)+\lambda\beta(\gamma+d)I^\ast+\nu\beta I^\ast\mu\sigma,\qquad Q(\lambda)=\big(\nu\lambda^2-\lambda(\sigma-\nu\beta I^\ast)-\nu\beta I^\ast\sigma\big)\mu,$$

where $\mu=\beta I^\ast e^{-\tau(d+\nu\beta I^\ast)}$ and $\sigma=\gamma+\nu\beta(1-1/\mathcal R_0-I^\ast)$. $\Re\lambda$ denotes the real part of $\lambda$.

**Proposition.** Any characteristic root $\lambda$ of the linearization at the endemic equilibrium with $\Re\lambda > 0$ satisfies $|\lambda|\le\max\{1,\hat a + \hat b + \hat c\}$ with $\hat a = d + \beta(\nu+1)$, $\hat b = \beta(\gamma + \beta(2\nu+1))$, $\hat c = 2\nu\beta^2(\gamma + \nu\beta)$, which localizes the roots for a continuation analysis in $\tau$.

## Expansion

Local stability of the endemic equilibrium is decided by a transcendental characteristic equation in $\lambda$ and $\tau$; the root bound confines unstable roots to a compact region, where roots crossing the imaginary axis are tracked numerically.

## Sources

- Maria Vittoria Barbarossa, Monika Polner, Gergely Röst, "Stability switches induced by immune system boosting in an SIRS model with discrete and distributed delays", arXiv (2016). Proposition 5 (Section 6). <https://doi.org/10.48550/arXiv.1606.03962>. Published version: SIAM Journal on Applied Mathematics 77(3) (2017), 905–923, <https://doi.org/10.1137/16m1077234>; the locator above refers to the arXiv version.
