# Pairs that can be visited twice in an episode have small rewards

Let $\mathcal{S}$ and $\mathcal{A}$ be finite sets with $S = |\mathcal{S}|$, let $P$ be a transition kernel, $R(s, a)$ a probability distribution on $[0, 1]$ for each pair $(s, a)$, $\mu$ an initial distribution and
$H \ge S$ a horizon. In an episode with stages $0, \dots, H - 1$, given the history and the current pair $(s_h, a_h) = (s, a)$, the reward $r_h \sim R(s, a)$ and the next state $s_{h+1} \sim P(\cdot \mid s, a)$
are drawn independently, and actions are chosen by a
[history-dependent randomized policy](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md).
Assume that for every such policy $\sum_{h=0}^{H-1} r_h \le 1$ almost surely.

If some policy visits a pair $(s, a)$ at two different stages of one episode with positive probability, then $R(s, a)$ is concentrated on $[0, 2S/H]$.

This is a stationary version of the [episodic MDP](episodic-mdp-with-stage-dependent-transitions.md), with random rewards and the total reward of an episode bounded by $1$.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)
- [History-dependent randomized policies and trajectory laws](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

None.

## Expansion

A good expansion states the bound $1/\lfloor H/S \rfloor$ that the proof gives, and the case of pairs that no policy visits twice.

## Sources

- The proof is derived here. The statement is Lemma 2.1 of Y. Li, R. Wang and L. F. Yang, "Settling the Horizon-Dependence of Sample Complexity in Reinforcement Learning", in the numbering of
  arXiv:2111.00633v1, <https://doi.org/10.1109/FOCS52979.2021.00097> (not read; unverified).
