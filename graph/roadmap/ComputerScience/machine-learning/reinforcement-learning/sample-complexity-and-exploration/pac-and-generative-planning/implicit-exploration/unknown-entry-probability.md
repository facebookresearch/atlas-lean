# Probability of playing an unknown entry

Let $M$ be a fixed-sum two-player stochastic game with a finite nonempty state set $S$ and a common finite nonempty action set $A$. An entry records the current state and the two actions played there. Fix a set $L \subseteq S \times A \times A$ of unknown entries, a starting state $s \in S$, a positive integer $T$ and policies $\pi$ and $\rho$ of the first player and the adversary.

Write $s_i$ for the state before play $i$, starting with $s_0=s$, and $(a_i,b_i)$ for the joint action. Given the history, including past actions and payoffs, draw the two actions independently according to the policies, then draw the next state from the transition law of $M$ for that entry. The **probability of playing an unknown entry** is

$$p_L(s,\pi,\rho,T) = \Pr_M^{s,\pi,\rho}\bigl(\exists i \in \{0,\ldots,T-1\}: (s_i,a_i,b_i) \in L\bigr).$$

A path contributes its probability only once, even if several of its entries lie in $L$. For $L=\varnothing$ the event is empty; for $L=S\times A\times A$ it is the entire sample space.

## Depends on

- [Fixed-sum two-player stochastic game](../../fixed-sum-stochastic-game.md)
- [History of a fixed-sum stochastic game](../../history.md)
- [Policy in a fixed-sum stochastic game](../../policy.md)
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [Prod Joint](../../../../../../InformationTheory/entropy-and-mutual-information/mutual-information-on-finite-types-in-nats/prod-joint.md)
- [T-step value of a policy pair in a fixed-sum stochastic game](../../average-value.md)

## Proof depends on

None.

## Sources

- R. I. Brafman and M. Tennenholtz, [*R-max: A General Polynomial Time Algorithm for Near-Optimal Reinforcement Learning*](https://www.jmlr.org/papers/volume3/brafman02a/brafman02a.pdf), *Journal of Machine Learning Research* 3 (2002), §2.1, pp. 216–217 (game and policies), and §4, pp. 222–224 (Definition 5 and the partition of paths in the proof of Lemma 6). Conditional independence of the two draws follows the convention of the linked policy-pair value, not an explicit condition in the paper.
