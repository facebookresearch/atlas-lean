# Simplex invariance in the vaccination SIS model

This page concerns the mean-field equations of an SIS epidemic with vaccination, testing and quarantine on an activity-driven temporal network. It asks whether the probabilities that an individual is susceptible, infectious or quarantined stay a probability vector over time, so that the equations are well defined.

**Model.** Each of $n$ individuals is susceptible (S), infectious with mild symptoms (I) or quarantined (Q). Encounters follow an activity-driven temporal network: every individual activates at unit rate and contacts a uniformly random other individual. An encounter with an I individual happens at close proximity with probability $1 - \sigma$ (a mildly symptomatic person keeps distance with probability $\sigma$), and transmits with per-contact probability $\lambda$ reduced by non-pharmaceutical interventions of effectiveness $\eta$ and by vaccination of a fraction $v$ of the population with effectiveness $\gamma_t$ against transmission: the factor is $(1-\eta)(1-\gamma_t v)\lambda$. A new infection is severe and goes straight to Q with probability $p_q(1 - \gamma_q v)$ ($\gamma_q$ the effectiveness against severe illness), otherwise to I. Infectious individuals are detected by testing at rate $c_t$ and quarantined, and I and Q individuals recover to S at rate $\beta$. In the mean-field equations for individual probabilities $(s_j, i_j, q_j)$, write $\Theta = 2(1-\eta)(1-\sigma)\lambda(1-\gamma_t v)$ and $\pi = 1 - p_q(1 - \gamma_q v)$.

**Mean-field equations.** Here $s_j(t)$, $i_j(t)$ and $q_j(t)$ are the probabilities that individual $j$ is in state S, I or Q at time $t$. For every individual $j$ they evolve as

$$\dot s_j = -\frac{\Theta\,s_j}{n-1}\sum_{k \ne j} i_k + \beta i_j + \beta q_j,$$

$$\dot i_j = \frac{\Theta\,\pi\,s_j}{n-1}\sum_{k \ne j} i_k - (\beta + c_t) i_j,$$

$$\dot q_j = \frac{\Theta\,(1-\pi)\,s_j}{n-1}\sum_{k \ne j} i_k + c_t i_j - \beta q_j.$$

**Lemma.** Under the mean-field equations above, the simplex $\{s_j, i_j, q_j \ge 0,\ s_j + i_j + q_j = 1\}$ is positively invariant for each individual.

## Sources

- Kathinka Frieswijk, Lorenzo Zino and Ming Cao, "Modelling the Effect of Vaccination and Human Behaviour on the Spread of Epidemic Diseases on Temporal Networks", in *2022 European Control Conference (ECC)*, IEEE, 2022, 2291–2296, <https://doi.org/10.23919/ecc55457.2022.9838287>. Preprint version: arXiv:2111.05590 (2021), model and control measures (Section 3), mean-field equations (Section 4), Lemma 1 (Section 5), <https://doi.org/10.48550/arXiv.2111.05590>.
