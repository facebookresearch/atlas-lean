# Trinomial transition law of the chain-binomial SVIR model

**Model.** A closed population of $n$ individuals is observed at integer times. Vaccine-induced immunity lasts a fixed $T_1$ time units (after which vaccinated individuals return to the susceptible class), infectiousness lasts a fixed $T_2$ time units, and recovery gives permanent immunity. The state $B(t)$ records the susceptibles $S(t)$ together with the vaccinated and infectious individuals stratified by time since vaccination or infection. Assume homogeneous mixing; each susceptible makes $N$ contacts per time step, each contact being with an infectious individual with probability $I(t-1)/(n-1)$, independently; each contact with an infectious individual transmits independently with probability $p$; and a susceptible who meets infectious individuals but is not infected seeks vaccination within the step with probability $\phi$.

**Theorem.** For $t \ge \max\{T_1, T_2\}$, $\{B(t)\}$ is a Markov chain. For each susceptible, the probability of infection in the step ending at time $t$ is

$$P_I(t) = 1 - \Bigl(1 - \frac{p\, I(t-1)}{n-1}\Bigr)^{N}.$$

Let $P_V(t)$ be the probability that the susceptible meets infectious individuals, is not infected and is vaccinated in that step, and $P_S(t) = 1 - P_I(t) - P_V(t)$. Given $S(t) = x_t$, the numbers $y$ newly vaccinated and $z$ newly infected at time $t+1$ (with $x_{t+1} = x_t - y - z$ remaining susceptible) have the trinomial law

$$\mathbb{P}\bigl(V_0(t+1) = y,\ I_0(t+1) = z \mid B(t)\bigr) = \binom{x_t}{y} \binom{x_t - y}{z} P_V^{\,y}\, P_I^{\,z}\, P_S^{\,x_t - y - z},$$

so that the newly vaccinated and newly infected counts are each binomial with success probabilities $P_V$ and $P_I$.

## Remarks

In the source, (4.6) prints the simplification of the sum (4.5) as "$P_{V}^{i}(t)\equiv P_{V}^{t}=\phi\left(1-\frac{pI(t-1)}{n-1}\right)^{N_{i}(t)}$"; (6.8) prints "$E[I(t)|B(0)]=I_{0}(0)+\sum_{k=1}^{t-1}E\left[S(t-k-1)\left(1-\left(1-\frac{pI(t-k-1)}{n-1}\right)^{N}\right)|B(0)\right]$"; and, for the Poisson-contact variant, (4.18) prints "$P^{i}_{V}(t)=1-P(T_{v}>t|T_{v}>t-1)=1-P(M(t)-M(t-1)=0)=1-e^{-\mu_{v}}$", with $P^{i}_{V}(t)+P^{i}_{I}(t)+P^{i}_{S}(t)=1$. As printed, all three fail: see the Expansion.

## Expansion

- Prove (derived, not stated in the source) that the sum (4.5), with $N$ contacts and $q = I(t-1)/(n-1)$, equals $\phi\sum_{j\ge1}\binom Nj q^j(1-q)^{N-j}(1-p)^j = \phi\bigl[(1-pq)^N-(1-q)^N\bigr]$, so that $P_V(t) = \phi\bigl[(1 - pI(t-1)/(n-1))^{N} - (1 - I(t-1)/(n-1))^{N}\bigr]$.
- Prove (derived, not stated in the source) that, while all infectious individuals are still within their infectious period, $\mathbb{E}[I(t) \mid B(0)] = I_0(0) + \sum_{k=0}^{t-1} \mathbb{E}\bigl[ S(t-k-1)\bigl(1 - (1 - p\, I(t-k-1)/(n-1))^{N}\bigr) \mid B(0) \bigr]$, the sum starting at $k = 0$.
- Prove (derived, not stated in the source) that if the number of contacts per step is Poisson with mean $\lambda$ and susceptibles who escape infection are vaccinated at constant rate $\mu_v$, the trinomial law holds with $P_I(t) = 1 - \exp(-p\lambda I(t-1)/(n-1))$ and $P_V(t) = \exp(-p\lambda I(t-1)/(n-1))(1 - e^{-\mu_v})$; and check that with $P_V(t) = 1 - e^{-\mu_v}$ and $P_S(t) = 1 - P_I(t) - P_V(t)$ the cell probabilities are not a probability vector when $p\lambda I(t-1)/(n-1) = \mu_v = 1$, where $P_S(t) = 2e^{-1} - 1 \lt 0$.

## Sources

- Divine Wanduku, "On a family of stochastic SVIR influenza epidemic models and maximum likelihood estimation", arXiv (2019). Theorem 3.1, Theorem 4.1, Lemma 4.1, Theorem 4.2, Theorem 6.1, Corollary 6.1. <https://doi.org/10.48550/arXiv.1901.05315> Published version: D. Wanduku, C. Newman, O. Jegede, B. Oluyede, "Modeling the stochastic dynamics of influenza epidemics with vaccination control, and the maximum likelihood estimation of model parameters", in Mathematical Modelling in Health, Social and Applied Sciences, Forum for Interdisciplinary Mathematics, Springer (2020) 23–72, <https://doi.org/10.1007/978-981-15-2286-4_2>.
