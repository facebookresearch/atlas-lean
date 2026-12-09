# Information states and recursive sufficient statistics for POMDPs

An information state compresses the growing action-observation history of a POMDP into a recursively updated representation that suffices to predict both expected one-step rewards and next information-state transitions.

Let a finite POMDP have finite state space $S$, action space $A$, observation space $O$, transition kernel $P(s' \mid s, a)$, observation kernel $Z(o \mid s', a)$, bounded reward $r : S \times A \to \mathbb{R}$, and initial belief $b_0 \in \Delta(S)$. Let $\mathcal{H}_t = (A \times O)^t$ be the space of action-observation histories $h_t = (a_0, o_1, \dots, a_{t-1}, o_t)$ up to time $t \ge 0$.

A collection of measurable maps $\sigma_t : \mathcal{H}_t \to \mathcal{Z}$ into a state space $\mathcal{Z}$ is an **information state** (or **sufficient statistic for dynamic programming**) if there exist an update map $\phi : \mathcal{Z} \times A \times O \to \mathcal{Z}$, a reward predictor $\hat{r} : \mathcal{Z} \times A \to \mathbb{R}$, and a transition kernel $\hat{P}$ from $\mathcal{Z} \times A$ to $\mathcal{Z}$ such that for every $t \ge 0$, every admissible history $h_t$ of positive probability, and every action $a_t \in A$:

1. **Recursive update.** $\sigma_{t+1}(h_t, a_t, o_{t+1}) = \phi(\sigma_t(h_t), a_t, o_{t+1})$.
2. **Reward sufficiency.** $\mathbb{E}[r(S_t, a_t) \mid H_t = h_t, A_t = a_t] = \hat{r}(\sigma_t(h_t), a_t)$.
3. **Transition sufficiency.** For every measurable $E \subseteq \mathcal{Z}$, $\Pr(\sigma_{t+1}(H_{t+1}) \in E \mid H_t = h_t, A_t = a_t) = \hat{P}(E \mid \sigma_t(h_t), a_t)$.

## Depends on

- [Finite POMDPs](../../../heuristic-search-and-planning/partially-observable-planning/finite-pomdps.md)
- [Belief update](../../../heuristic-search-and-planning/partially-observable-planning/belief-update.md)

## Proof depends on

- [Finite POMDPs](../../../heuristic-search-and-planning/partially-observable-planning/finite-pomdps.md)
- [Belief update](../../../heuristic-search-and-planning/partially-observable-planning/belief-update.md)

## Sources

- J. Subramanian, A. Sinha, R. Seraj, and A. Mahajan, *Approximate information state for approximate planning and reinforcement learning in partially observed systems*, Journal of Machine Learning Research 23(12) (2022), 1–83, Definition 2. <https://jmlr.csail.mit.edu/papers/volume23/20-1165/20-1165.pdf>
