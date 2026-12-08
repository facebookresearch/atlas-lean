# Stability of the infection-dominant SIRS model

This page concerns the discrete-time SIRS epidemic on a network with direct immunization, in the case where infection wins over simultaneous vaccination. It asks when the disease-free fixed point of the mean-field map is locally or globally stable.

**Setting.** Let $G$ be a connected graph on $n$ nodes with adjacency matrix $A$, largest eigenvalue $\lambda_{\max}(A)$ and neighbourhoods $N_i$ (the set of neighbours of node $i$). Each node is susceptible, infected or recovered. Fix probabilities $\beta \in [0,1]$, $\delta \in (0,1]$, $\gamma \in (0,1]$. Here $\beta$ is the infection probability on each link, $\delta$ is the recovery probability and $\gamma$ is the probability that a recovered node returns to susceptible.

**Direct immunization.** Allow a susceptible node to become recovered (vaccinated) with probability $\theta \in [0,1]$ per step, where $\gamma\theta \ne 1$ (if $\gamma = \theta = 1$, disease-free nodes alternate between susceptible and recovered and the chain does not converge, as the source notes). In the *infection-dominant model*, a node that is both infected and vaccinated becomes infected. Let $m_i$ be the number of infected neighbours of node $i$. Then a susceptible node becomes infected with probability $1 - (1-\beta)^{m_i}$, becomes recovered with probability $(1-\beta)^{m_i}\theta$, and otherwise stays susceptible. An infected node recovers with probability $\delta$, and a recovered node returns to susceptible with probability $\gamma$.

**Mean-field map.** The numbers $P_{R,i}(t)$ and $P_{I,i}(t)$ approximate the probabilities that node $i$ is recovered or infected at time $t$, with $P_{R,i}, P_{I,i} \ge 0$ and $P_{R,i} + P_{I,i} \le 1$. The mean-field map of this model is

$$
P_{R,i}(t+1) = (1-\gamma)P_{R,i}(t) + \delta P_{I,i}(t) + \theta\prod_{j\in N_i}(1-\beta P_{I,j}(t))\,(1 - P_{R,i}(t) - P_{I,i}(t)),
$$

$$
P_{I,i}(t+1) = (1-\delta)P_{I,i}(t) + \Big(1 - \prod_{j\in N_i}(1 - \beta P_{I,j}(t))\Big)(1 - P_{R,i}(t) - P_{I,i}(t)).
$$

Its disease-free fixed point is $P_{R,i} = \frac{\theta}{\gamma+\theta}$, $P_{I,i} = 0$ for every $i$. A fixed point is locally stable if every trajectory that starts close enough to it converges to it. It is globally stable if every trajectory converges to it.

**Proposition.** In the infection-dominant model, the disease-free fixed point of the mean-field map is locally stable if $\frac{\gamma}{\gamma+\theta}\frac{\beta}{\delta}\lambda_{\max}(A) < 1$ and globally stable if $\frac{\beta}{\delta}\lambda_{\max}(A) < 1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Immunization adds a $\theta$-dependent loss from the susceptible class, which rescales the infection block of the linearisation.

## Sources

- Navid Azizan Ruhi and Babak Hassibi, "SIRS Epidemics on Complex Networks: Concurrence of Exact Markov Chain and Approximated Models", arXiv:1503.07576 (2015), Section V.A, Proposition V.1, <https://doi.org/10.48550/arXiv.1503.07576>. Published version: 54th IEEE Conference on Decision and Control (CDC 2015), 2919–2926, <https://doi.org/10.1109/CDC.2015.7402660>; the locator above refers to the arXiv version.
