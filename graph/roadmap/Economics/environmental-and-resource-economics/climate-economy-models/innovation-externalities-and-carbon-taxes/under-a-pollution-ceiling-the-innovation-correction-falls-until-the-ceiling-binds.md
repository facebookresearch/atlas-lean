# Under a pollution ceiling the innovation correction falls until the ceiling binds

Work in the [abatement sector with endogenous innovation](abatement-innovation-model.md). Replace damages by a ceiling: the planner minimizes $\sum_{t\ge1}\delta^{t-1}[Z_t + R_t + X_t]$ subject to the technology, knowledge accumulation, the stock dynamics and $S_t \le \bar S$. The source keeps the first-order conditions for $Z$, $X$, $R$ and knowledge, and replaces the Pigouvian condition by $\theta_t = \delta(1-\varepsilon)\theta_{t+1} + \mu_t$, with $\mu_t \ge 0$ the multiplier of the ceiling. Let $T$ be the first period in which the ceiling binds.

As on [efficient carbon taxes and research subsidies with innovation](efficient-carbon-taxes-and-research-subsidies-with-innovation.md), write $\varphi_t = \tau_{t+1}A_{t+1}/(\tau_t A_t)$ for the expenditure growth factor and $x_t = \eta_t H_t/(\tau_t A_t)$. Write $\kappa = \delta(1-\psi) \in (0, 1)$. Two cases are considered:

- *first best*, with $\tau_t = \theta_t$ and research subsidy $s_{r,t} = 1 - (1-\beta)\gamma/(\psi x_t)$, where the knowledge condition reads $x_t = (1-\beta)\gamma + \kappa\varphi_t x_{t+1}$;
- *second best*, with the carbon price as the only instrument, where that page's knowledge condition and price relation read

    $$
    x_t[1 + (1-\beta)\gamma c] = (1-\beta)\gamma + \kappa\varphi_t x_{t+1}
    $$

    and $\theta_t = \tau_t(1 - c\,x_t)$, with $c = \psi/(\alpha + \beta\gamma)$.

In both cases these relations involve neither the damage function nor the Pigouvian condition, and they are taken as hypotheses here.

**Theorem.** Suppose $\varphi_t > 0$ and $x_t > 0$ for all $t$, the transversality condition $\kappa^n\varphi_t\varphi_{t+1}\cdots\varphi_{t+n-1}x_{t+n} \to 0$ as $n \to \infty$ holds for every $t$, and

- (G) for every $t < T$ and every $s > t$, $\varphi_t > \varphi_s$.

Then for $1 \le t < T$, $x_{t+1} < x_t$. Consequently, in the first best the research subsidy $s_{r,t}$ falls strictly from each period $t < T$ to the next. In the second best, the relative gap $1 - \theta_t/\tau_t = (\tau_t - \theta_t)/\tau_t$ between the efficient carbon price and the shadow price $\theta_t$ also falls strictly from each period $t < T$ to the next.

**Proof.** In either case $x_t = a + b\varphi_t x_{t+1}$ with $a > 0$ and $0 < b \le \kappa$. In the first best $a = (1-\beta)\gamma$ and $b = \kappa$. In the second best $a = (1-\beta)\gamma/(1 + (1-\beta)\gamma c)$ and $b = \kappa/(1 + (1-\beta)\gamma c)$. Iterating $N$ times,

$$
x_t = a\sum_{n=0}^{N-1} b^n\prod_{k=0}^{n-1}\varphi_{t+k} + b^N\prod_{k=0}^{N-1}\varphi_{t+k}\; x_{t+N}.
$$

Since $b \le \kappa$, the remainder is at most $\kappa^N\prod_k\varphi_{t+k}\,x_{t+N}$, which tends to $0$. So $x_t = a\sum_{n\ge0}b^n\prod_{k=0}^{n-1}\varphi_{t+k}$, a convergent series of positive terms, with the empty product equal to $1$. In the series for $x_{t+1}$, the term of index $n \ge 1$ equals the corresponding term for $x_t$ multiplied by $\varphi_{t+n}/\varphi_t$, which is $< 1$ by (G) when $t < T$. The terms of index $0$ agree. Hence $x_{t+1} < x_t$.

In the first best, $s_{r,t} = 1 - (1-\beta)\gamma/(\psi x_t)$ is strictly increasing in $x_t > 0$, so it falls. In the second best, $1 - \theta_t/\tau_t = c\,x_t$ with $c > 0$.

This is the source's Proposition 3. Hypothesis (G) includes the comparison of $\varphi_t$ with $\varphi_T$, which the step above uses when $t + n = T$.

## Depends on

- [Abatement sector with endogenous innovation](abatement-innovation-model.md)
- [Efficient carbon taxes and research subsidies with innovation externalities](efficient-carbon-taxes-and-research-subsidies-with-innovation.md)

## Proof depends on

None beyond the pages linked under Depends on.

## Sources

- R. Gerlagh, S. Kverndokk and K. E. Rosendahl, "Optimal timing of climate change policy: interaction between carbon taxes and innovation externalities", *Environmental and Resource Economics* 43(3):369–390, 2009, <https://doi.org/10.1007/s10640-009-9271-y>; published version: Section 4, problem (40), condition (41) and Proposition 3 with its proof, printed pp. 381–382.
