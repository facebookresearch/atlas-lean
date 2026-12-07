# Subcritical bound on the survival probability

This page is about the probability that the effective-degree branching process approximating an early SIR epidemic on a configuration-model network is still alive at a given time, when the process is subcritical. It answers how this survival probability can be bounded above by elementary functions of time.

**Model.** $N$ individuals form a configuration-model network with degree law $p_k = \mathbb{P}(D = k)$, $k \le k_{\max}$, where $D$ is the degree of a typical individual, with mean $\mu_D$ and size-biased law $\tilde p_k = k p_k/\mu_D$ (the degree $\tilde D$ of a neighbor). Infectives recover at rate $\gamma$ and transmit along each edge to a susceptible neighbor at rate $\tau$. Building the network as the epidemic progresses, an infective of type $k$ is one with $k$ unpaired stubs. For large $N$ the early epidemic is a continuous-time multitype branching process $\mathbf{Z}(t) = (Z_k(t))_{k \le k_{\max}}$: a type-$k$ individual recovers at rate $\gamma$, and at rate $\tau k$ it uses a stub, becoming type $k-1$ and creating a new infective of type $l$ with probability $\tilde p_{l+1}$ (its remaining stubs). With unbounded degrees there is no maximum degree $k_{\max}$, and the types are all $k \ge 0$.

**Notation.** $Z^{(k)}(t)$ is the total number of individuals alive at time $t$ when the process starts from one individual of type $k$, and $\pi_k(t) = \mathbb{P}(Z^{(k)}(t) = 0)$ is the probability of extinction by time $t$, so $1 - \pi_k(t)$ is the survival probability. $\mu_{\tilde D - 2} = \mathbb{E}\tilde D - 2$, and $r = \tau\mu_{\tilde D - 2} - \gamma$ is the real-time growth rate; the subcritical case is $r < 0$.

**Theorem.** For each type $k$ and time $t \ge 0$, in the subcritical case $r < 0$ the survival probability obeys $1 - \pi_k(t) \le k\,\mu_{\tilde D - 2}^{-1}(e^{rt} - e^{-\gamma t}) + e^{-\gamma t}$, read as $k\tau t e^{-\gamma t} + e^{-\gamma t}$ when $\mathbb{E}\tilde D = 2$ (also for unbounded degrees with $\mathbb{E}\tilde D < \infty$).

## Depends on

- [Generation sizes of the branching process](../../../stochastic-epidemic-models/branching-process-approximation-of-early-epidemi/bp-size.md)

## Proof depends on

- [Closed form of the mean prevalence](closed-form-of-the-mean-prevalence.md)

## Expansion

Markov's inequality $\mathbb{P}(Z > 0) \le \mathbb{E}Z$, applied to $Z = Z^{(k)}(t)$ with its exact mean, gives the subcritical bound.

## Sources

- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", Journal of Mathematical Biology 75 (2017), 577–619, <https://doi.org/10.1007/s00285-016-1092-3>. Published version of arXiv:1601.07415, cited next; locators there refer to the arXiv version.
- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", arXiv (2016). Section 7, the upper bound on the survival probability $q_k(t)$ in the subcritical case. <https://doi.org/10.48550/arXiv.1601.07415>
