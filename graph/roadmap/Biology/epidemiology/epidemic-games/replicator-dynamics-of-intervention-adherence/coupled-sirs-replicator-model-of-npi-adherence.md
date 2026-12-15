# Coupled SIRS–replicator model of NPI adherence

**Model.** In a population of constant size, $S, I, R = 1 - S - I$ are susceptible, infected and recovered fractions and $x \in [0,1]$ is the fraction adhering to a symmetric non-pharmaceutical intervention (NPI) that multiplies the focal individual's transmission risk by $p \in (0,1)$ for each adhering party in an encounter (by $p^2$ when both adhere), as encoded in the payoffs below. With transmission rate $\beta > 0$, recovery rate $\gamma > 0$, birth and death rate $\mu > 0$, rate of waning immunity $\delta \ge 0$, perceived risk of infection $\xi > 0$ and adherence cost $c > 0$, the payoffs of non-adherers and adherers are

$$\pi_N = -\beta I \xi (1 - x) - p \beta I \xi x, \qquad \pi_A = p\, \pi_N - c,$$

and

$$\begin{aligned}
\dot S &= \mu - b(x)\beta S I - \mu S + \delta(1 - S - I),\\
\dot I &= b(x)\beta S I - (\gamma + \mu) I,\\
\dot x &= x(1 - x)(\pi_A - \pi_N), \qquad b(x) = p x + (1 - x).
\end{aligned}$$

The adherence equation is the two-strategy replicator equation for the fitnesses $(\pi_N, \pi_A)$, since $x(\pi_A - \bar\pi) = x(1-x)(\pi_A - \pi_N)$ for the mean payoff $\bar\pi = x\pi_A + (1-x)\pi_N$. Let $\mathcal{R}_0 = \beta/(\gamma + \mu)$. The state space is $\{(S, I, x) : S, I \ge 0,\ S + I \le 1,\ 0 \le x \le 1\}$, and stability below is relative to it.

**Equilibria and stability.**

1. Disease-free equilibria $(S, I, x) = (1, 0, 0)$ and $(1, 0, 1)$. The first is locally asymptotically stable if $\mathcal{R}_0 < 1$ and unstable if $\mathcal{R}_0 > 1$; the second is always unstable (adherence is costly when there is no infection).
2. Endemic equilibria with no or full adherence: $x = 0$, $S^* = 1/\mathcal{R}_0$, $I^* = \frac{\mu + \delta}{\mu + \delta + \gamma}\big(1 - \frac{1}{\mathcal{R}_0}\big)$; and $x = 1$, $S^* = 1/(p\mathcal{R}_0)$, $I^* = \frac{\mu + \delta}{\mu + \delta + \gamma}\big(1 - \frac{1}{p\mathcal{R}_0}\big)$, the latter existing only if $p\mathcal{R}_0 > 1$.
3. A partial-adherence endemic equilibrium with

    $$I^*_m = \frac{\mu + \delta}{(1-p)(\gamma + \mu)(\mu + \delta)\,\xi/c + \gamma + \mu + \delta}, \qquad S^*_m = \frac{(1-p)(\gamma+\mu)\,\xi}{c}\, I^*_m, \qquad x^*_m = \frac{1}{1-p}\Big(1 - \frac{\gamma + \mu}{\beta S^*_m}\Big),$$

    which exists iff $0 < x^*_m < 1$. All three quantities depend on $c$ and $\xi$ only through the cost-to-risk ratio $c/\xi$. Whenever it exists it is locally stable, and the no- and full-adherence endemic equilibria are then unstable. In particular, if $\mathcal{R}_0 > 1$, no adherence is stable exactly when $c/\xi \ge (\mathcal{R}_0 - 1)(1-p)(\gamma+\mu)(\mu+\delta)/(\gamma+\mu+\delta)$, i.e. when $x^*_m \le 0$.

**With vaccination** (fraction $q \in [0,1]$ of births vaccinated, susceptibles vaccinated at rate $\nu \ge 0$, vaccinated hosts joining $R = 1 - S - I$), the $S$-equation becomes

$$\dot S = \mu(1-q) - b(x)\beta S I - (\mu + \nu) S + \delta(1 - S - I),$$

with the $I$- and $x$-equations unchanged. The disease-free susceptible fraction is $S^0 = \frac{\mu(1-q) + \delta}{\mu + \nu + \delta}$ and the reproduction number $\mathcal{R}_0(\nu) = \mathcal{R}_0 S^0$. The no-adherence endemic equilibrium has $S^* = 1/\mathcal{R}_0$ and $I^* = \big[\mu(1-q) + \delta - (\mu + \nu + \delta)/\mathcal{R}_0\big]/(\gamma + \mu + \delta)$, the full-adherence one the same with $\mathcal{R}_0$ replaced by $p\mathcal{R}_0$, and the partial-adherence one has $S^*_m = \frac{(1-p)(\gamma+\mu)\,\xi}{c}\, I^*_m$, $x^*_m$ as above and

$$I^*_m = \frac{\mu(1-q) + \delta}{(1-p)(\gamma + \mu)(\mu + \nu + \delta)\,\xi/c + \gamma + \mu + \delta}.$$

## Remarks

The source calls $\beta$ the transmission rate, $\mu$ the birth (and death) rate, $\gamma$ the recovery rate and $\delta$ the rate of waning immunity (Model Framework), vaccinates susceptibles "at rate $\nu$" (Materials and Methods B.1), and treats $S$, $I$, $R$ and $x_A$ as fractions of the population; its formulas divide by $\beta$ and by $\gamma + \mu$. It states no sign conditions on these rates and no state space: the conditions $\beta, \gamma, \mu > 0$ and $\delta, \nu \ge 0$, and the state space with stability relative to it, are left implicit there.

## Depends on

- [Solution of the replicator equation](../../../population-dynamics/replicator-dynamics-and-evolutionary-stability/replicator-dynamics/is-solution.md)

## Expansion

Adherers gain from adherence only by lowering their own infection risk: $\pi_A - \pi_N = (1-p)\xi\, b(x)\beta I - c$, so adherence spreads when the expected reduction in perceived infection loss exceeds its cost. At an interior equilibrium this payoff difference vanishes, $(1-p)\xi\, b\beta I = c$, while $b\beta S = \gamma + \mu$ and the $S$-equation give $\mu + \delta = (\mu + \delta)S + (\gamma + \mu + \delta)I$; solving these three equations gives the formulas for $I^*_m, S^*_m, x^*_m$. The replicator equation here is the payoff-difference-linear social learning rule of [replicator equation](../../../population-dynamics/replicator-dynamics-and-evolutionary-stability/replicator-dynamics/is-solution.md). The model shows a tension across scales: vaccination lowers prevalence and hence the incentive to adhere, so equilibrium adherence can fall as vaccination rises, partially offsetting its benefit.

Without these conditions the statement fails (derived here, not stated in the source). With $\mu = \delta = 0$, every point $(S, 0, 0)$ and $(S, 0, 1)$ is an equilibrium, since at $I = 0$ we get $\dot S = \dot I = 0$ and $\dot x = -c\,x(1-x)$, so $(1, 0, 0)$ is not asymptotically stable even when $\mathcal{R}_0 < 1$. With vaccination, $\mu = 1$, $\delta = q = 0$ and $\nu = -1$ leave no disease-free equilibrium and make $S^0$ divide by zero, while $\nu = -2$ gives the disease-free equilibrium $(-1, 0, 0)$, with $\mathcal{R}_0 S^0 = -\mathcal{R}_0 < 1$, which is unstable since $\partial \dot S/\partial S = 1$ there. And when $c/\xi$ equals the threshold of item 3, solutions starting with $x$ slightly below $0$ leave the no-adherence equilibrium, so its stability there holds only relative to the state space.

## Sources

- C. M. Saad-Roy, A. Traulsen, "Dynamics in a behavioral–epidemiological model for individual adherence to a nonpharmaceutical intervention", Proceedings of the National Academy of Sciences USA 120 (2023) e2311584120, Model Framework (equations [1]–[3]), Materials and Methods A (equilibria [4]–[6], Theorems 1–2 of the SI Appendix) and B (vaccination model [7]–[10], Theorem 3), <https://doi.org/10.1073/pnas.2311584120>.
