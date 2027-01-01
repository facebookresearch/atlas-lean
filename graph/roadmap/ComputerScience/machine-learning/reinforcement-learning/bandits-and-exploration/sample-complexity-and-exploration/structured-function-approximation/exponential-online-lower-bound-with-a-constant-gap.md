# Exponential online lower bound under linear realizability and a constant gap

In online episodic reinforcement learning, linear realizability of $Q^\ast$ together with a constant minimum gap does not make learning easy: exponentially many episodes in $\min\{d, H\}$ can be necessary.

**Setting.** An [episodic Markov decision process](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md) has finite sets $\mathcal S$ and $\mathcal A$ of states and actions, a horizon $H$, transition probabilities that are the same at all stages, rewards in $[-1, 1]$ that may depend on the stage, and an initial state $s_1$. An online algorithm interacts with it only through episodes that start in $s_1$, and then outputs a policy. It knows $\mathcal S$, $\mathcal A$, $H$, $s_1$ and a feature map $\phi \colon \mathcal S \times \mathcal A \to \mathbb R^d$, and it may be randomized. There are two assumptions on the process:

1. *Realizability*: for every $h \le H$ there is $\theta^\ast_h \in \mathbb R^d$ with $Q^\ast_h(s, a) = \langle \phi(s, a), \theta^\ast_h \rangle$ for all $(s, a)$, and $\lVert \theta^\ast_h \rVert_2 \le 2$, $\lVert \phi(s, a) \rVert_2 \le 1$.
2. *Minimum gap*: with $\Delta_h(s, a) = V^\ast_h(s) - Q^\ast_h(s, a)$, every positive $\Delta_h(s, a)$ is at least $\Delta_{\min}$.

**Theorem.** There are universal constants $c_1 > 0$ and $C$ such that for all integers $d, H \ge C$ there are finite sets $\mathcal S$ and $\mathcal A$ and a feature map $\phi \colon \mathcal S \times \mathcal A \to \mathbb R^d$ with the following property. For every online algorithm that uses at most $2^{c_1 \min\{d, H\}}$ episodes there is a process with these data that satisfies both assumptions with $\Delta_{\min} = \frac1{24}$, and on which the algorithm outputs, with probability at most $0.1$ only, a policy $\pi$ with

$$
V^\pi(s_1) \ge V^\ast(s_1) - 0.05 .
$$

**Scope.** The number of actions in the construction is exponential in $d$. The assumptions concern $Q^\ast$ and not the transitions. The condition $d, H \ge C$ cannot be dropped: for $d = H = 1$ an algorithm that uses no episode and guesses the sign of $\theta^\ast_1$ outputs an optimal policy with probability at least $\frac12$.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../../online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md), for the policies

## Proof depends on

- [Leaking complete graph processes](leaking-complete-graph-processes.md)
- [Realizability, gap and leakage of leaking complete graph processes](realizability-and-gap-of-leaking-complete-graph-processes.md)
- [Exponential superposition capacity of almost-orthogonal frames](../../../../transformers-and-language-models/mechanistic-interpretability/exponential-superposition-capacity-via-jl.md), for exponentially many vectors with small inner products

## Expansion

A good expansion compares the runs of the algorithm on the processes $M_{a^\ast}$ with its run on one process without a special action, which agree until the special action is played or an episode reaches the last stage outside of the terminal state.

## Sources

- Y. Wang, R. Wang and S. M. Kakade, "An Exponential Lower Bound for Linearly Realizable MDP with Constant Suboptimality Gap", Advances in Neural Information Processing Systems 34 (NeurIPS 2021). Numbers from arXiv:2103.12690v2: Section 3 (setting), Assumptions 1 and 2, Theorem 1 (not read; unverified). <https://arxiv.org/abs/2103.12690v2>, for the lower bound. The proof is derived here.
