# Minimal expected reward of a POMDP

A *Markov decision process* $M = (S, I, G, \mathit{Act}, P, \mathit{rew})$ has finite sets of states $S$, a nonempty set $I \subseteq S$ of uniformly distributed initial states, goal states $G \subseteq S$ and a nonempty action set $\mathit{Act}$, a transition probability function $P : S \times \mathit{Act} \to \mathrm{Dist}(S)$ and a reward function $\mathit{rew} : S \to \mathbb{R}_{\ge 0}$ on states. A *strategy* maps nonempty finite state sequences to distributions over actions. The expected reward of a strategy sums, over the paths from an initial state to their first goal state, the path probability times the reward accumulated strictly before the first visit to a goal, divided by $|I|$, and is infinite if the goal is not reached with probability one. Equipping $M$ with an observation function $\mathit{obs} : S \to O \cup \{o_G\}$, with a reserved observation $o_G \notin O$ such that $\mathit{obs}(s) = o_G$ if and only if $s \in G$, yields a POMDP $M[\mathit{obs}]$ whose strategies must be observation-based: writing $\mathit{obs}(\pi) = \mathit{obs}(s_0)\, \alpha_0\, \mathit{obs}(s_1) \cdots \alpha_{n-1}\, \mathit{obs}(s_n)$ for the observation path of a path $\pi = s_0 \alpha_0 s_1 \cdots s_n$, interleaving observations with the actions taken, a strategy chooses the same action distribution after any two paths with the same observation path (Definition 5 of the source). $\mathrm{MinExpRew}(M[\mathit{obs}])$ is the infimum of the expected reward over these strategies.

## Depends on

- [Finite POMDPs](finite-pomdps.md)
- [Markov decision processes and adversaries](../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/markov-decision-processes-and-adversaries.md)

## Sources

- Alyzia-Maria Konsta, Alberto Lluch Lafuente and Christoph Matheja, "What Should Be Observed for Optimal Reward in POMDPs?", Computer Aided Verification (CAV 2024), Lecture Notes in Computer Science, pp. 373–394, 2024, <https://doi.org/10.1007/978-3-031-65633-0_17>; read in arXiv:2405.10768v2, <https://arxiv.org/abs/2405.10768v2>: Section 2, Definitions 1 to 5 (MDPs, strategies, expected rewards, POMDPs and observation-based strategies) and the definition of $\mathrm{MinExpRew}$.
