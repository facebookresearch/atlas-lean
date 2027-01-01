# Testing threshold of the vaccination SIS model

This page concerns an SIS epidemic with vaccination, non-pharmaceutical interventions, testing and quarantine on an activity-driven temporal network. It asks how high the testing rate must be for the disease-free state of the mean-field dynamics to be stable in a large population.

**Model.** Each of $n$ individuals is susceptible (S), infectious with mild symptoms (I) or quarantined (Q). Encounters follow an activity-driven temporal network: every individual activates at unit rate and contacts a uniformly random other individual. An encounter with an I individual happens at close proximity with probability $1 - \sigma$ (a mildly symptomatic person keeps distance with probability $\sigma$), and transmits with per-contact probability $\lambda$ reduced by non-pharmaceutical interventions of effectiveness $\eta$ and by vaccination of a fraction $v$ of the population with effectiveness $\gamma_t$ against transmission: the factor is $(1-\eta)(1-\gamma_t v)\lambda$. A new infection is severe and goes straight to Q with probability $p_q(1 - \gamma_q v)$ ($\gamma_q$ the effectiveness against severe illness), otherwise to I. Infectious individuals are detected by testing at rate $c_t$ and quarantined, and I and Q individuals recover to S at rate $\beta$. In the mean-field equations for individual probabilities $(s_j, i_j, q_j)$, write $\Theta = 2(1-\eta)(1-\sigma)\lambda(1-\gamma_t v)$ and $\pi = 1 - p_q(1 - \gamma_q v)$.

**Mean-field equations.** Here $s_j(t)$, $i_j(t)$ and $q_j(t)$ are the probabilities that individual $j$ is in state S, I or Q at time $t$. For every individual $j$ they evolve as

$$\dot s_j = -\frac{\Theta\,s_j}{n-1}\sum_{k \ne j} i_k + \beta i_j + \beta q_j,$$

$$\dot i_j = \frac{\Theta\,\pi\,s_j}{n-1}\sum_{k \ne j} i_k - (\beta + c_t) i_j,$$

$$\dot q_j = \frac{\Theta\,(1-\pi)\,s_j}{n-1}\sum_{k \ne j} i_k + c_t i_j - \beta q_j.$$

**Population averages.** The population-averaged state is $(y_s, y_i, y_q)$, with $y_s = \frac{1}{n}\sum_j s_j$, $y_i = \frac{1}{n}\sum_j i_j$ and $y_q = \frac{1}{n}\sum_j q_j$, the average probabilities that a randomly chosen individual is S, I or Q. The disease-free equilibrium is $(y_s, y_i, y_q) = (1, 0, 0)$.

**Theorem.** In the limit $n \to \infty$ the epidemic threshold for the testing rate is $\bar c_t = \Theta\,\pi - \beta$: the population-averaged state $(y_s, y_i, y_q)$ has the disease-free equilibrium $(1, 0, 0)$, which is locally asymptotically stable when $c_t > \bar c_t$.

## Remarks

The source's claims beyond the statement above. The threshold decreases with the vaccine's effectiveness $\gamma_t$ against transmission and increases with its effectiveness $\gamma_q$ against severe illness, $\partial\bar c_t/\partial\gamma_t < 0$ and $\partial\bar c_t/\partial\gamma_q > 0$, so high effectiveness against severe illness hinders complete eradication (Section 5, Remark 1). Vaccination can thus be a double-edged sword: in some cases it might favour resurgent outbreaks, calling for higher testing rates, more cautiousness and responsibility among the population, or the reintroduction of non-pharmaceutical interventions (Abstract; Section 5, after Remark 3).

## Sources

- Kathinka Frieswijk, Lorenzo Zino and Ming Cao, "Modelling the Effect of Vaccination and Human Behaviour on the Spread of Epidemic Diseases on Temporal Networks", in *2022 European Control Conference (ECC)*, IEEE, 2022, 2291–2296, <https://doi.org/10.23919/ecc55457.2022.9838287>. Preprint version: arXiv:2111.05590 (2021), model and control measures (Section 3), mean-field equations (Section 4), Theorem 1, Remark 1, Remark 3 and the paragraph after it (Section 5), Abstract, <https://doi.org/10.48550/arXiv.2111.05590>.
