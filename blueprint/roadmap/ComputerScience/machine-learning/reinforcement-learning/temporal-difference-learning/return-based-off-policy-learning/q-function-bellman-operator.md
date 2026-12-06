# Q-function Bellman operator of a stochastic policy

Let $M$ be a [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) with finitely
many states $S$ and actions $A$, real rewards $r(x, a)$ and real transition values $P(x' \mid x, a)$, which need not be
nonnegative or sum to $1$, let $\gamma$ be a real number and let $\pi$ be a
[stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md). The operator sends a
Q-function $Q : S \times A \to \mathbb{R}$ to the Q-function $T^\pi Q = r + \gamma P^\pi Q$. Here the reward is the
Q-function $(x, a) \mapsto r(x, a)$, and $P^\pi Q$ is the product of the
[matrix](../../../../not-yet-classified/simulation-lemma-q/state-action-kernel.md) $P^\pi$ on state–action pairs with
entries $P^\pi((x, a), (x', a')) = P(x' \mid x, a)\, \pi(a' \mid x')$ and the vector $Q$:
$(P^\pi Q)(x, a) = \sum_{x' \in S} \sum_{a' \in A} P(x' \mid x, a)\, \pi(a' \mid x')\, Q(x', a')$.

## Remarks

- *The source.* Munos, Stepleton, Harutyunyan and Bellemare state: "We consider an agent interacting with a Markov
  Decision Process $(\mathcal{X}, \mathcal{A}, \gamma, P, r)$. $\mathcal{X}$ is a finite state space, $\mathcal{A}$ the
  action space, $\gamma \in [0, 1)$ the discount factor, $P$ the transition function mapping state-action pairs
  $(x, a) \in \mathcal{X} \times \mathcal{A}$ to distributions over $\mathcal{X}$, and
  $r : \mathcal{X} \times \mathcal{A} \to [-R_{\mathrm{MAX}}, R_{\mathrm{MAX}}]$ is the reward function. For notational
  simplicity we will consider a finite action space [...]. A policy $\pi$ is a mapping from $\mathcal{X}$ to a
  distribution over $\mathcal{A}$. A Q-function $Q$ maps each state-action pair $(x, a)$ to a value in $\mathbb{R}$; in
  particular, the reward $r$ is a Q-function. For a policy $\pi$ we define the operator $P^\pi$:
  $(P^\pi Q)(x, a) := \sum_{x' \in \mathcal{X}} \sum_{a' \in \mathcal{A}} P(x' \mid x, a) \pi(a' \mid x') Q(x', a')$."
  and "The Bellman operator $\mathcal{T}^\pi$ for a policy $\pi$ is defined as
  $\mathcal{T}^\pi Q := r + \gamma P^\pi Q$" (Section 1, p. 2).
- *How the page extends the source.* The statement takes any finite sets of states and actions, any real rewards and
  transition values and any real $\gamma$; the source takes $\gamma \in [0, 1)$, transition distributions and rewards
  in $[-R_{\mathrm{MAX}}, R_{\mathrm{MAX}}]$. The page writes $T^\pi$ for the source's $\mathcal{T}^\pi$.
- *Notation.* The source writes "$\mathbb{E}_\pi Q(x, \cdot) := \sum_a \pi(a|x) Q(x, a)$" (Section 2, p. 3); the pages
  of this topic write $(\mathbb{E}_\pi Q)(x) = \sum_{a \in A} \pi(a \mid x)\, Q(x, a)$. Throughout this topic, for
  nonempty sets of states and actions, $\|Q\| = \max_{x,a} |Q(x,a)|$ is the sup norm ("Throughout, we write
  $\| \cdot \|$ for supremum norm", Section 1, p. 2), $e$ is the Q-function equal to $1$ everywhere ("$e$ is the vector
  with 1-components", Theorem 2, p. 5), and an inequality between Q-functions is meant at every pair.
- *Another operator.* The operator of
  [Bellman operator of a policy](../../../../heuristic-search-and-planning/value-iteration/policy-bellman.md) is a
  different object: it acts on state values and takes a deterministic policy.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*,
  Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2,
  <https://arxiv.org/abs/1606.02647v2>: Section 1 (p. 2, the setting, the definitions of $P^\pi$ and of the Bellman
  operator $\mathcal{T}^\pi$, and the supremum norm), Section 2 (p. 3, the notation $\mathbb{E}_\pi Q$), Theorem 2
  (p. 5, the vector $e$).
