# Expected cost of a policy with a terminal cost

Let a stochastic Markov decision process have finite nonempty state and action sets $S$ and $A$, transition probabilities $P(y\mid x,a)$ and real costs $c(x,a)$. Fix a terminal cost $g:S\to\mathbb R$, a discount $\gamma\ge 0$, an integer $N\ge 0$ and deterministic rules $\pi_k:S\to A$ for $1\le k\le N$.

Write $V_k$ for the terminal-value return with $k$ transitions left, using $c$ as the stage payoff: $V_0=g$ and $V_k=T_{\pi_k}V_{k-1}$ for $1\le k\le N$, where $T_{\pi_k}$ is the policy Bellman operator with discount $\gamma$.

For each $s\in S$, take expectation under the policy chain with remaining time, started at $(s,N)$. With $S_t$ the physical state and $A_t=\pi_{N-t}(S_t)$ for $t<N$,

$$
V_N(s)=\mathbb E_{(s,N)}\!\left[\sum_{0\le t<N}\gamma^t c(S_t,A_t)+\gamma^N g(S_N)\right].
$$

For $N=0$ the sum is empty and the return is $g(s)$, including when $\gamma=0$ ($0^0=1$). For $N>0$ and $\gamma=0$ the return is $c(s,\pi_N(s))$.

## Depends on

- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Bellman operator of a policy](../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)
- [Terminal-value return of a policy](../../../heuristic-search-and-planning/markov-decision-processes/finite-horizon-optimality-with-terminal-values/finite-horizon-policy-value-terminal.md)
- [Policy chain with a remaining-time coordinate](remaining-time-policy-chain.md)
- [Expectation under the chain started from a point](../../../../Probability/markov-chains/construction-of-markov-chains/markov-expectation.md)

## Proof depends on

- [Finite Horizon Policy Value Terminal zero](../../../heuristic-search-and-planning/markov-decision-processes/finite-horizon-optimality-with-terminal-values/finite-horizon-policy-value-terminal-zer.md)
- [Successor equation for the terminal-value return](../../../heuristic-search-and-planning/markov-decision-processes/finite-horizon-optimality-with-terminal-values/finite-horizon-policy-value-terminal-suc.md)
- [Markov property](../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-property-full.md)
- [Law of total expectation](../../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md)

## Sources

- D. P. Bertsekas and S. E. Shreve, [*Stochastic Optimal Control: The Discrete-Time Case*](https://web.mit.edu/dimitrib/www/SOC_1978.pdf), Athena Scientific, 1996, read in the copy of this edition on the first author's MIT site, §8.1, Definitions 8.1 to 8.3 and (4) to (5), pp. 188–191; §8.2, Definition 8.4 and Lemma 8.1, (16) to (17), pp. 194–195, for positive discount. The instance has $N+1$ stages on the space of §10.1, Definition 10.2, p. 245, with stage cost $c$ at positive remaining times and $g$ at remaining time zero.
- R. S. Sutton and A. G. Barto, [*Reinforcement Learning: An Introduction*](http://incompleteideas.net/book/RLbook2020.pdf), 2nd ed., MIT Press, 2018, authors' 2020 PDF, §3.3, p. 55, (3.8) and (3.9): the immediate payoff convention at zero discount.
