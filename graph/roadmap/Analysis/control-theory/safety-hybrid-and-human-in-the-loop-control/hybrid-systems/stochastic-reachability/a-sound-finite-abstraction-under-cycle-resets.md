# A sound finite abstraction under cycle resets

Let $S$ be the state space of a cycle-reset stochastic hybrid system with transition kernel $K$ and let $B\subseteq S$ be measurable. There is a finite stochastic transition system with state space $Q$, Markov kernel $K_Q$ and a measurable map $\alpha:S\to Q$ satisfying the following conditions.

- The target $B$ and each location slice are unions of fibres of $\alpha$.
- For every initial probability law $\mu$ on $S$, the measures $\alpha_*(\mu K)$ and $(\alpha_*\mu)K_Q$ have the same null sets. Here $\alpha_*$ denotes pushforward and $\mu K$ is the next-state law.
- For every such $\mu$ and every $C\subseteq Q$, if the finite system from $\alpha_*\mu$ almost surely visits $C$, the original system from $\mu$ almost surely visits $\alpha^{-1}(C)$.

## Depends on

- [Strong resets on simple cycles](strong-resets-on-simple-cycles.md)
- [Reachability tests for a stochastic hybrid system](reachability-tests-for-a-stochastic-hybrid-system.md)
- [A probability law at every input](../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)

## Proof depends on

- [Decisiveness under cycle resets](decisiveness-under-cycle-resets.md): used for soundness.

## Expansion

Separate refinement by positive one-step predecessors, termination under the cycle condition and transfer of almost-sure reachability. Existence alone does not supply an effective procedure.

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, notation on p. 151, Definition 2.3, p. 152, and Definitions 2.9–2.10, pp. 154–155 (one-step laws, compatibility and soundness); §3.2, Proposition 3.11, p. 160 (existence).
