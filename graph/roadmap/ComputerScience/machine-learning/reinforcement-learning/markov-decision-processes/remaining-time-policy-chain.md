# Policy chain with a remaining-time coordinate

Fix a stochastic Markov decision process with finite nonempty state and action sets $S$ and $A$ and transition probabilities $P(y\mid x,a)$. Let $N\ge 0$ be an integer. For each $k=1,\ldots,N$, let $\pi_k:S\to A$ be the decision rule with $k$ transitions left.

The chain for this policy starts at $(s,N)$ for a given $s\in S$. Its state space is $S\times\{0,\ldots,N\}$ together with a separate absorbing state $\partial$, all with the discrete $\sigma$-algebra. For $k>0$ the transition probabilities out of $(x,k)$ are

$$
K\big((x,k),(y,k-1)\big)=P(y\mid x,\pi_k(x))\qquad(y\in S).
$$

From $(x,0)$ and from $\partial$ the next state is $\partial$ with probability one. All other entries of $K$ are zero.

Under the Markov chain path measure for this initial state and kernel, write the successive states through time $N$ as $(S_t,N-t)$ almost surely. The policy trajectory records the physical states $S_0,\ldots,S_N$ and the actions $A_t=\pi_{N-t}(S_t)$ for $0\le t<N$. There is no decision at time $N$.

## Depends on

- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Deterministic policy as a stochastic policy](../stochastic-policies-and-discounted-occupancy/of-det.md)
- [Transition matrix of a stochastic policy](../stochastic-policies-and-discounted-occupancy/policy-kernel.md)
- [Markov chain path measure](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)

## Proof depends on

- [Action probabilities of a deterministic policy](../stochastic-policies-and-discounted-occupancy/of-det-prob.md)
- [A stochastic policy induces a stochastic matrix](../stochastic-policies-and-discounted-occupancy/policy-kernel-mem.md)
- [Markov chain construction theorem](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-construction.md)

## Sources

- D. P. Bertsekas and S. E. Shreve, [*Stochastic Optimal Control: The Discrete-Time Case*](https://web.mit.edu/dimitrib/www/SOC_1978.pdf), Athena Scientific, 1996, read in the copy of this edition on the first author's MIT site, §8.1, Definition 8.2 and (4), pp. 190–191, for the policy and trajectory law; §10.1, Definition 10.2, (4) to (9), p. 245, for the stage coordinate and absorbing state. The stages here are $0,\ldots,N$, with a single possible control at the last stage.
- F. Pardo, A. Tavakoli, V. Levdik and P. Kormushev, [*Time Limits in Reinforcement Learning*](https://proceedings.mlr.press/v80/pardo18a/pardo18a.pdf), ICML, PMLR 80, 2018, §2, p. 4047, (3) and (4): indexing the layers by time remaining rather than time elapsed.
