# Probabilistic bisimulation equivalence on Markov decision processes

Two states of a Markov decision process are probabilistically bisimilar if they belong to an equivalence relation preserving one-step rewards and total transition probabilities into every equivalence class under every action.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite Markov decision process with finite nonempty state space $S$, finite nonempty action space $A$, transition probabilities $P(s' \mid s, a)$, and reward function $r : S \times A \to \mathbb{R}$.

An equivalence relation $E \subseteq S \times S$ is a **probabilistic bisimulation** (or **stochastic bisimulation**) on $\mathcal{M}$ if for every $(s, t) \in E$ and every action $a \in A$:

1. **Reward agreement.** $r(s, a) = r(t, a)$.
2. **Block transition agreement.** For every equivalence class $C \in S / E$,

$$
\sum_{s' \in C} P(s' \mid s, a) = \sum_{s' \in C} P(s' \mid t, a).
$$

The union of all probabilistic bisimulations on $\mathcal{M}$ is again an equivalence relation and a probabilistic bisimulation, called **MDP bisimilarity** and denoted $\sim$. Extending Larsen–Skou probabilistic bisimulation from labelled transition systems to MDPs, $\sim$ is the coarsest reward- and transition-preserving state partition.

## Depends on

- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Bisimilarity transfers multistep transitions](../../../process-calculi/bisimulation/mtr.md)

## Proof depends on

- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Bisimilarity transfers multistep transitions](../../../process-calculi/bisimulation/mtr.md)

## Sources

- R. Givan, T. Dean, and M. Greig, *Equivalence notions and model minimization in Markov decision processes*, Artificial Intelligence 147(1–2) (2003), 163–223, Definition 2 and Section 3. <https://doi.org/10.1016/S0004-3702(02)00376-4>
- N. Ferns, P. Panangaden, and D. Precup, *Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40(6) (2011), 1662–1714, Section 2. <https://doi.org/10.1137/10080484X>
