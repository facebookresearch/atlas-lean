# Extreme-event attribution: Probability Ratio and Fraction of Attributable Risk

With event probabilities $p_0 > 0$ in a counterfactual climate and $p_1 > 0$ in the factual one, the probability ratio $\mathrm{PR} = p_1/p_0$ and the fraction of attributable risk $\mathrm{FAR} = 1 - p_0/p_1$ satisfy $\mathrm{FAR} = 1 - 1/\mathrm{PR}$, and with independent years $\mathrm{PR} = T_0/T_1$ for the return periods $T_j = 1/p_j$.

**Setting.** An event $E$ (for example, the annual maximum temperature exceeding a fixed threshold) has probability $p_0 \in (0, 1]$ per year in a fixed counterfactual climate without the forcing under study and probability $p_1 \in (0, 1]$ per year in the fixed factual climate, with years independent in each climate. Define

$$
\mathrm{PR} = \frac{p_1}{p_0}, \qquad \mathrm{FAR} = 1 - \frac{p_0}{p_1} .
$$

**Theorem.**

**1. FAR and PR.** $\mathrm{FAR} = 1 - 1/\mathrm{PR} \in (-\infty, 1)$. Moreover $\mathrm{FAR} > 0$ if and only if $\mathrm{PR} > 1$, $\mathrm{FAR} = 0$ if and only if $\mathrm{PR} = 1$, and $\mathrm{FAR} \to 1$ as $\mathrm{PR} \to \infty$.

**2. Sensitivity of FAR.** As a function of $(p_0, p_1) \in (0, 1]^2$,

$$
\frac{\partial\,\mathrm{FAR}}{\partial p_0} = -\frac{1}{p_1}, \qquad \frac{\partial\,\mathrm{FAR}}{\partial p_1} = \frac{p_0}{p_1^2} ,
$$

so errors in the estimated probabilities are amplified when $p_1$ is small.

**3. Return periods.** In climate $j \in \{0, 1\}$, counting from just before year $1$, the year $W_j$ of the first event satisfies $P(W_j = n + 1) = p_j (1 - p_j)^n$ for $n \ge 0$, so its mean, the return period, is $T_j = 1/p_j$, and

$$
\mathrm{PR} = \frac{p_1}{p_0} = \frac{T_0}{T_1} .
$$

**Proof.** (1) $p_0/p_1 = 1/\mathrm{PR}$ with $\mathrm{PR} \in (0, \infty)$, and $x \mapsto 1 - 1/x$ is strictly increasing on $(0, \infty)$ with value $0$ at $x = 1$ and limit $1$ at infinity. (2) Differentiate $1 - p_0 p_1^{-1}$. (3) Independence of years gives the geometric law, and by the [weighted geometric series identity](../../../hydrology-and-surface-processes/part-01/flood-frequency-and-return-period/weighted-geometric-tsum-eq-inv.md), $\mathbb{E}[W_j] = \sum_{n \ge 0}(n + 1)\,p_j(1 - p_j)^n = 1/p_j$.

**Interpretation.** $\mathrm{PR} > 1$ means the forcing made the event more likely; $\mathrm{FAR}$ is the fraction of the factual probability that would be absent without it. In practice $p_0$ and $p_1$ are estimated from fitted extreme-value models of observations or simulations, and the uncertainty in those fits carries over to both measures.

## Depends on

- [Weighted geometric series for the mean recurrence time sums to 1/p](../../../hydrology-and-surface-processes/part-01/flood-frequency-and-return-period/weighted-geometric-tsum-eq-inv.md)

## Proof depends on

- [Weighted geometric series for the mean recurrence time sums to 1/p](../../../hydrology-and-surface-processes/part-01/flood-frequency-and-return-period/weighted-geometric-tsum-eq-inv.md)

## Sources

- M. Allen, Liability for climate change, Nature 421 (2003), 891–892, [DOI:10.1038/421891a](https://doi.org/10.1038/421891a) (attributable-risk framing)
- P. A. Stott, D. A. Stone, and M. R. Allen, Human contribution to the European heatwave of 2003, Nature 432 (2004), 610–614, [DOI:10.1038/nature03089](https://doi.org/10.1038/nature03089) (FAR applied to an observed event)
- C. J. Paciorek, D. A. Stone, and M. F. Wehner, Quantifying statistical uncertainty in the attribution of human influence on severe weather, Weather Clim. Extremes 20 (2018), 69–80, [DOI:10.1016/j.wace.2018.01.002](https://doi.org/10.1016/j.wace.2018.01.002) (risk ratio and FAR and their estimation)
- S. Philip, S. Kew, G. J. van Oldenborgh, et al., A protocol for probabilistic extreme event attribution analyses, Adv. Stat. Clim. Meteorol. Oceanogr. 6 (2020), 177–203, Sections 2–3 (attribution framing) and Section 4.3 (probability ratio with return periods $\tau_j = 1/p_j$), [DOI:10.5194/ascmo-6-177-2020](https://doi.org/10.5194/ascmo-6-177-2020)
