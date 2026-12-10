# Delay-induced stability switches at coexistence

This page asks how the stability of the coexistence equilibrium of a juvenile–adult predator–prey delay system can change as the maturation delay $\tau$ grows. The question is hard because the coefficients of the characteristic equation themselves depend on $\tau$.

**Setting.** Prey $R(t)$ grow logistically with net growth rate $r>0$ and carrying capacity $K>0$. Predators are split by age into juveniles (younger than the maturation age $\tau$) and adults, with constant per-capita death rates $\mu_1$ (juveniles) and $\mu_2$ (adults). Newborns are produced by adults at rate $b_2h(R,P_2)$, where $b_2$ is the adult fertility rate and $h$ is a nondecreasing function of food intake. $P_1(t)$ and $P_2(t)$ are the total juvenile and adult predator populations, $g$ is the functional response (the rate at which prey die by predation), and $\delta$ is a nondecreasing function that gives how predation depends on the predator classes. Integrating the age-structured (Lotka–Sharpe) equations over the two age classes gives, for $t \ge \tau$, the closed delay system

$$\begin{aligned} R'(t) &= r\Bigl(1 - \frac{R(t)}{K}\Bigr)R(t) - g(t)\,\delta\bigl(P_1(t),P_2(t)\bigr),\\ P_1'(t) &= -\mu_1P_1(t) + b_2h(t)P_2(t) - b_2h(t-\tau)\,e^{-\mu_1\tau}P_2(t-\tau),\\ P_2'(t) &= b_2h(t-\tau)\,e^{-\mu_1\tau}P_2(t-\tau) - \mu_2P_2(t), \end{aligned}$$

where $h(t) = h(R(t),P_2(t))$ and $e^{-\mu_1\tau}$ is the probability of surviving the juvenile stage. A coexistence equilibrium $E_C = (R^*,P_1^*,P_2^*)$ is an equilibrium of this system with all components positive. Its coordinates depend on $\tau$. The subscripts $R$ and $P_2$ on $g$ and $h$ denote partial derivatives with respect to $R$ and $P_2$, and $\delta'$ is the derivative of $\delta(P_2)$. A characteristic root $\lambda$ is a complex number that solves the characteristic equation of the linearization at $E_C$, and $y$ denotes a real number. A stability switch is a change of the stability of $E_C$ as $\tau$ increases, that is, a characteristic root crossing the imaginary axis.

**Coefficients.** Set

$$\beta = \frac{2r}{K}R^* + g_R(R^*,P_2^*)\,\delta(P_2^*) - r, \qquad \gamma = b_2h(R^*,P_2^*) + b_2h_{P_2}(R^*,P_2^*)\,P_2^*,$$

$$\varepsilon = b_2h_R(R^*,P_2^*)\,P_2^*\big(g_{P_2}(R^*,P_2^*)\,\delta(P_2^*) + g(R^*,P_2^*)\,\delta'(P_2^*)\big),$$

$$M(\tau) = \beta^2 + \mu_2^2 - e^{-2\mu_1\tau}\gamma^2, \qquad N(\tau) = e^{-2\mu_1\tau}(\gamma\beta - \varepsilon)^2 - \mu_2^2\beta^2.$$

**Theorem.** Assume that predation is due to adults only, $\delta(P_1,P_2) = \delta(P_2)$, that the functional response is $g(t) = g(R(t),P_2(t))$, and that there is a unique coexistence equilibrium $E_C = (R^*,P_1^*,P_2^*)$, and let $\beta$, $\gamma$, $\varepsilon$, $M(\tau)$ and $N(\tau)$ be as above, all evaluated at the $\tau$-dependent point $E_C$. Then $P_1$ decouples (giving the root $\lambda = -\mu_1$), and linearizing at $E_C$ gives a characteristic equation $P(\lambda;\tau) + Q(\lambda;\tau)e^{-\lambda\tau} = 0$ with $P(\lambda;\tau) = \lambda^2 + (\beta + \mu_2)\lambda + \mu_2\beta$ and $Q(\lambda;\tau) = -e^{-\mu_1\tau}(\gamma\lambda + \gamma\beta - \varepsilon)$, whose coefficients depend on $\tau$ through $e^{-\mu_1\tau}$ and through $E_C$ itself. Purely imaginary roots $\lambda = iy$ require $F(y;\tau) = |P(iy;\tau)|^2 - |Q(iy;\tau)|^2 = y^4 + M(\tau)y^2 - N(\tau) = 0$. If moreover $\beta(\gamma - \mu_2e^{\mu_1\tau}) \ne \varepsilon$ (so that $\lambda = 0$ is not a root), then by the Beretta–Kuang criterion stability switches of $E_C$ can occur only for delays in the set where $M(\tau) \ge 0$ and $N(\tau) > 0$, or where $M(\tau) < 0$ and $N(\tau) \ge -M(\tau)^2/4$. Outside this set, increasing $\tau$ produces no switch.

## Expansion

The switching criterion is the Beretta–Kuang geometric method for characteristic equations with delay-dependent coefficients.

## Sources

- Marcel Mohr, Maria Vittoria Barbarossa, Christina Kuttler, "Predator-Prey Interactions, Age Structures and Delay Equations", arXiv (2013). Section "Analytical Results", subsection "The case $\tau>0$", Theorem (stability switches). <https://doi.org/10.48550/arXiv.1308.2532>. Published version: Mathematical Modelling of Natural Phenomena 9(1) (2014), 92–107, <https://doi.org/10.1051/mmnp/20149107>; locators above refer to the arXiv version.
