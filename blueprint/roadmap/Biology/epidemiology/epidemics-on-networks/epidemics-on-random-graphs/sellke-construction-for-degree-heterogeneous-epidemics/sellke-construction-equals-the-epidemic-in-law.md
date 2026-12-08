# Sellke construction equals the epidemic in law

This page concerns a stochastic epidemic in a population whose individuals have different integer degrees. It compares that epidemic with its Sellke construction, where each susceptible gets a random resistance to the accumulated infectious pressure. It asks whether the two processes describe the same random evolution.

**Model (discrete heterogeneous stochastic epidemic).** A population of $N$ individuals is given. Individual $i$ has an integer *degree* $K_i \sim D$ (probabilities $d_k$), an infectious period $T_i \sim \Gamma$ with values in $[0,\infty)$, and a state $X_i(t) \in \{S, I, R\}$. Each pair $i, j$ makes contacts at the points of a Poisson process of rate $\tau K_i K_j$; a contact between a susceptible and an infective makes the susceptible infective, and an individual infected at time $t$ is removed at time $t + T_i$. All degrees, periods and contact processes are independent. Here $D$ is the degree distribution, $\Gamma$ is the infectious period distribution, $\tau > 0$ is the transmission parameter, and the initial states are the values $X_i(0)$.

**Sellke construction.** Give each initially susceptible individual a *resistance* $Q_i \sim \mathrm{Exp}(K_i)$, independent of everything else, and give initial infectives resistance $0$. Define the *infectious pressure*

$$ \Lambda(t) = \tau \int_0^t \sum_{j=1}^N K_j\, \mathbf 1_{\{X_j(u) = I\}}\, du, $$

and let a susceptible become infective at the first time $t$ with $Q_i < \Lambda(t)$. Here $\mathrm{Exp}(K_i)$ is the exponential law with rate $K_i$, and $\mathbf 1_{\{\cdot\}}$ is the indicator of an event.

**Lemma.** The Sellke construction and the epidemic above, with the same $D$, $\Gamma$, $N$, $\tau$ and initial states, are equal in law.

## Expansion

Since $\Pr(Q_i > q) = e^{-K_i q}$, the conditional probability of escaping infection during $[t, t+\delta t]$ given escape up to $t$ is $\exp(-K_i(\Lambda(t+\delta t) - \Lambda(t))) = 1 - \tau K_i \sum_j K_j \mathbf 1_{\{X_j(t)=I\}}\,\delta t + o(\delta t)$, matching the Poisson contact hazard in the original model, which gives the lemma.

## Sources

- Thomas House, "Non-Markovian stochastic epidemics in extremely heterogeneous populations", arXiv:1403.2878 (2014), Section 2.3 (Lemma 1). <https://doi.org/10.48550/arXiv.1403.2878>. Published version: Mathematical Modelling of Natural Phenomena 9(2) (2014), 153–160, <https://doi.org/10.1051/mmnp/20149210>; locators above refer to the arXiv version.
