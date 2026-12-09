# Fixed-temperature Gibbs law is stationary

This page concerns simulated annealing run at one fixed temperature, viewed as a Metropolis–Hastings chain on a finite set, and asks which law that chain leaves invariant. It concerns the chain at a fixed temperature and says nothing about the time-inhomogeneous annealing chain.

Let $V$ be a real function on a finite nonempty set $S$ and, for $T > 0$, let $\pi_T(x) = \exp(-V(x)/T)/Z_T$ with $Z_T = \sum_{y \in S} \exp(-V(y)/T)$ be the Gibbs law at temperature $T$. A proposal $Q$ is a transition matrix on $S$. It is symmetric when $Q(x,y) = Q(y,x)$ for all $x, y \in S$. The Metropolis–Hastings chain with proposal $Q$ and target $\pi_T$ proposes a move from $x$ to $y$ with probability $Q(x,y)$ and accepts it with probability $a(x,y)$, staying at $x$ otherwise. For a symmetric $Q$, $a(x,y) = \min\{1, \pi_T(y)/\pi_T(x)\}$. The chain's transition matrix is $P_T(x,y) = Q(x,y)\,a(x,y)$ for $y \neq x$ and $P_T(x,x) = 1 - \sum_{y \neq x} P_T(x,y)$. A law $\pi$ on $S$ satisfies detailed balance for $P_T$ when $\pi(x)P_T(x,y) = \pi(y)P_T(y,x)$ for all $x, y \in S$. It is stationary for $P_T$ when $\sum_{x \in S} \pi(x)P_T(x,y) = \pi(y)$ for all $y \in S$.

**Theorem.** For a symmetric proposal $Q$, the Metropolis–Hastings chain with target $\pi_T$ accepts a proposed move from $x$ to $y$ with probability $\min\{1, \exp(-(V(y) - V(x))/T)\}$, which is the acceptance rule of simulated annealing at the fixed temperature $T$; so $\pi_T$ satisfies detailed balance for that chain and is stationary for it.

## Depends on

- [Metropolis–Hastings step](../../machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/mh-step.md)

## Proof depends on

- [Detailed balance for Metropolis–Hastings](../../machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/mh-detailed-balance.md)
- [Detailed balance gives a stationary distribution](../../machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/bind-eq-of-detailed-balance.md)

## Sources

- D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, American Mathematical Society (author copy), Section 3.2.1. <https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf>
