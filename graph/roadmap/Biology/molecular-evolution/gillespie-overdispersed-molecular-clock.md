# Gillespie's overdispersed molecular clock theorem

This node covers J. H. Gillespie's theorem (1984, 1991) that episodic selection produces an overdispersed molecular clock, whereas strict neutrality predicts a Poisson clock. Under strictly neutral substitution with constant rate $\mu$, the number of substitutions $N(t)$ in time $t$ is Poisson($\mu t$), so its index of dispersion is $R(t) = \operatorname{Var}(N(t)) / \mathbb{E}[N(t)] = 1$. Gillespie's episodic model is a compound renewal process: selective episodes are separated by i.i.d. positive waiting times $\tau_k$ with coefficient of variation $C_V(\tau)$, and episode $k$ triggers a burst of $B_k$ adaptive substitutions, the pairs $(\tau_k, B_k)$ being i.i.d. with $\tau_k$ independent of $B_k$, $\mathbb{E}[B] > 0$, and finite second moments. Then the asymptotic index of dispersion is

$$
\lim_{t \to \infty} R(t) = \frac{\operatorname{Var}(B)}{\mathbb{E}[B]} + \mathbb{E}[B]\, C_V(\tau)^2 ,
$$

so the clock is overdispersed, $\lim_{t \to \infty} R(t) > 1$, if and only if $\operatorname{Var}(B)/\mathbb{E}[B] + \mathbb{E}[B]\, C_V(\tau)^2 > 1$. In Gillespie's case of Poisson episodes (exponential waiting times, $C_V(\tau) = 1$) the limit is $\mathbb{E}[B^2]/\mathbb{E}[B] \ge 1$, and it exceeds $1$ if and only if $\mathbb{P}(B \ge 2) > 0$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Proof that strictly neutral infinite-sites substitution yields a homogeneous Poisson process with index of dispersion $R(t) = 1$.
2. Formulation of Gillespie's compound renewal / episodic-selection substitution process with random episode waiting times $\tau_k$ and random substitution bursts $B_k$.
3. Renewal-reward CLT and variance-to-mean limit proving $R(t) \to \operatorname{Var}(B)/\mathbb{E}[B] + \mathbb{E}[B] C_V^2(\tau)$, and the Poisson-episode identity $\operatorname{Var}(B)/\mathbb{E}[B] + \mathbb{E}[B] = \mathbb{E}[B^2]/\mathbb{E}[B]$.

## Sources

- J. H. Gillespie, "The molecular clock may be an episodic clock", *Proceedings of the National Academy of Sciences* 81 (1984), 8009–8013.
- J. H. Gillespie, *The Causes of Molecular Evolution*, Oxford University Press, New York, 1991.
