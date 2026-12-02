# Item response models with a continuous latent trait

An item response model with a continuous latent trait, for binary items indexed by a set $I$, consists of a probability measure $G$ on $\mathbb R$, the ability distribution, which need not have a density, and measurable item response functions $P_i : \mathbb R \to [0, 1]$, $i \in I$, the value $P_i(\theta)$ being read as the probability of a positive response to item $i$ at ability $\theta$.

## Remarks

- For finite $I$, the observed law of the response pattern, the mixture over $G$ of the conditional law at $\theta$, under which the responses are independent with success probabilities $P_i(\theta)$, gives a response pattern $x : I \to \{0, 1\}$ the probability $\int_{\mathbb R} \prod_{i \in I} \pi_i(\theta, x_i)\, G(d\theta)$, where $\pi_i(\theta, 1) = P_i(\theta)$ and $\pi_i(\theta, 0) = 1 - P_i(\theta)$ ([Response Law real singleton](response-law-real-singleton.md)).
- Logistic item response functions $P_i(\theta) = \sigma(a_i(\theta - b_i))$, with $\sigma(t) = 1 / (1 + e^{-t})$, make the conditional law at $\theta$ that of the [two-parameter logistic model](two-parameter-logistic-model.md) ([Response PMF eq two PL](response-pmf-eq-two-pl.md)), and with $a_i = 1$ that of the [Rasch model](rasch-model-response-law.md) ([Response PMF eq rasch](response-pmf-eq-rasch.md)).
- When $G$ is the image of a law $p$ on a finite set of latent classes under a measurable map $z \mapsto \theta_z$, as every $G$ supported on finitely many points is, the observed law is the finite latent-class mixture, with weights $p(z)$, of the conditional laws at the abilities $\theta_z$ ([Response Law eq finite mixture](response-law-eq-finite-mixture.md)).

## Sources

- F. M. Lord, *Applications of Item Response Theory to Practical Testing Problems*, Lawrence Erlbaum, 1980
- G. Rasch, *Probabilistic Models for Some Intelligence and Attainment Tests*, Danish Institute for Educational Research, 1960
