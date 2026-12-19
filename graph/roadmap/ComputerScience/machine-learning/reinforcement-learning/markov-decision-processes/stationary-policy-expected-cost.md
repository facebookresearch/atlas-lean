# Expected discounted cost of a stationary policy

Let a stochastic Markov decision process have finite nonempty state and action sets $S$ and $A$, transition probabilities $P(y\mid x,a)$ and bounded real costs $c(x,a)$. Fix a deterministic stationary policy $\pi:S\to A$ and a discount $0\le\gamma<1$. Write $V^\pi$ for the unique fixed point of the policy Bellman operator with $c$ in the reward slot.

For $s\in S$, take the Markov chain on $S\times A$ with the discrete $\sigma$-algebra, started at $(s,\pi(s))$. Its state-action kernel sends $(x,a)$ to $(y,\pi(y))$ with probability $P(y\mid x,a)$. Write $(S_t,A_t)$ for its coordinates and $\mathbb E_s^\pi$ for expectation under this path measure.

For every $s\in S$,

$$
V^\pi(s)=\mathbb E_s^\pi\!\left[\sum_{t=0}^{\infty}\gamma^t c(S_t,A_t)\right].
$$

The series converges absolutely on every path. At $\gamma=0$ only the initial cost contributes.

## Depends on

- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Deterministic policy as a stochastic policy](../stochastic-policies-and-discounted-occupancy/of-det.md)
- [State Action Kernel](../../../not-yet-classified/simulation-lemma-q/state-action-kernel.md)
- [Markov chain path measure](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)
- [Expectation under the chain started from a point](../../../../Probability/markov-chains/construction-of-markov-chains/markov-expectation.md)
- [Bellman operator of a policy](../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)
- [Value of a policy](../../../heuristic-search-and-planning/value-iteration/policy-value.md)

## Proof depends on

- [Action probabilities of a deterministic policy](../stochastic-policies-and-discounted-occupancy/of-det-prob.md)
- [State Action Kernel mem](../../../not-yet-classified/simulation-lemma-q/state-action-kernel-mem.md)
- [Markov chain construction theorem](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-construction.md)
- [Summability of a bounded discounted stream](../../../../Analysis/sequences-and-series/convergence/truncation-error-of-discounted-sums/summable-discounted.md)
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [Integrability of bounded test functions](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integrable-of-bounded.md)
- [Markov property](../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-property-full.md)
- [Law of total expectation](../../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md)
- [Uniqueness of the solution of a policy's Bellman equation](../../../heuristic-search-and-planning/value-iteration/eq-policy-value-of-policy-bellman-eq.md)

## Background

- [Value of a stochastic policy](../stochastic-policies-and-discounted-occupancy/stoch-value.md)
- [Compatibility with deterministic policies](../stochastic-policies-and-discounted-occupancy/stoch-value-of-det.md)
- [Stationary deterministic policies embed with their values](../../../heuristic-search-and-planning/markov-decision-processes/discounted-value-of-stationary.md)

## Sources

- R. S. Sutton and A. G. Barto, [*Reinforcement Learning: An Introduction*](http://incompleteideas.net/book/RLbook2020.pdf), 2nd ed., MIT Press, 2018, authors' 2020 PDF: §3.1, (3.1) to (3.4) for the trajectory; §3.3, (3.8) to (3.10) for bounded streams and the zero discount; §3.5, (3.12) to (3.14) for the return and first-step calculation, here with action $\pi(x)$ and reward $R_{t+1}=c(S_t,A_t)$.
- D. P. Bertsekas and S. E. Shreve, [*Stochastic Optimal Control: The Discrete-Time Case*](https://web.mit.edu/dimitrib/www/SOC_1978.pdf), Athena Scientific, 1996, read in the copy of this edition on the first author's MIT site, §9.1, case (D), Definitions 9.2 and 9.3, (1), p. 214, and §9.4, Propositions 9.9 and 9.11, pp. 226–227: the trajectory expectation and its characterization as the unique bounded policy fixed point for $0<\gamma<1$.
