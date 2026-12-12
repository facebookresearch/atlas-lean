# Gillespie's overdispersed molecular clock theorem

This node covers J. H. Gillespie's theorem (1984, 1991) establishing that episodic selection and fluctuating-environment models produce an overdispersed molecular clock, whereas strict neutral mutation predicts a Poisson clock. Under strictly neutral substitution with constant mutation rate $\mu$, the number of substitutions $N(t)$ in time $t$ is Poisson($\mu t$), so its index of dispersion satisfies $R(t) = \operatorname{Var}(N(t)) / \mathbb{E}[N(t)] = 1$. In contrast, under Gillespie's doubly stochastic (Cox-process) episodic selection models—where environmental shifts occur as a renewal or Poisson process and each shift triggers a burst of $B_k$ adaptive substitutions on the mutational landscape—the asymptotic index of dispersion satisfies

$$
\lim_{t \to \infty} R(t) = \frac{\operatorname{Var}(B)}{\mathbb{E}[B]} + \mathbb{E}[B]\, C_V^2(\tau) > 1
$$

whenever burst sizes exceed $1$ or inter-episode waiting times $\tau$ have coefficient of variation $C_V(\tau) > 0$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Proof that strictly neutral infinite-sites substitution yields a homogeneous Poisson process with index of dispersion $R(t) = 1$.
2. Formulation of Gillespie's compound renewal / episodic-selection substitution process with random episode waiting times $\tau_k$ and random substitution bursts $B_k$.
3. Renewal-reward CLT and variance-to-mean limit proving $R(t) \to \operatorname{Var}(B)/\mathbb{E}[B] + \mathbb{E}[B] C_V^2(\tau)$ and characterizing strict overdispersion $R > 1$.

## Sources

- J. H. Gillespie, "The molecular clock may be an episodic clock", *Proceedings of the National Academy of Sciences* 81 (1984), 8009–8013.
- J. H. Gillespie, *The Causes of Molecular Evolution*, Oxford University Press, New York, 1991.
