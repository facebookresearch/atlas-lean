# Law of the infinite trajectory of a history-dependent policy

Let a finite MDP have
states $S$, actions $A$ with sets $A(s)$ of available actions and transition probabilities
$p(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$, let $\pi$ be a history-dependent
randomized policy, which assigns to every history $h_t = (x_0, a_0, \dots, x_t)$ a probability
distribution $\pi(\cdot \mid h_t)$ on $A(x_t)$, and let $s_0 \in S$. The law of the infinite
trajectory $(x_0, a_0, x_1, a_1, \dots)$ that $\pi$ generates from $s_0$ is the probability
measure on $(S \times A)^{\mathbb{N}}$ given by the Ionescu–Tulcea theorem for the initial law
of $(x_0, a_0)$, under which $x_0 = s_0$ and $a_0 \sim \pi(\cdot \mid s_0)$, and the kernels that
give the law of $(x_{t+1}, a_{t+1})$ after $(x_0, a_0, \dots, x_t, a_t)$, under which
$x_{t+1} \sim p(\cdot \mid x_t, a_t)$ and then $a_{t+1} \sim \pi(\cdot \mid h_{t+1})$.

In Lean, the MDP is `M : MDP S A ℝ` on finite types `S` and `A` with `hM : M.Stochastic`, the
policy is `π : HistoryPolicy available`, and a trajectory is `ω : ℕ → S × A`, the point `ω t`
being $(x_t, a_t)$; the σ-algebras on `S` and `A` are any in which singletons are measurable,
which on finite types are the discrete ones. The measure is Mathlib's Ionescu–Tulcea trajectory
measure `ProbabilityTheory.Kernel.trajMeasure`.

## Sources

- A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*, working draft of June 27, 2026, Section 1.1.1 (pp. 3–4): the agent starts in a state $s_0 \sim \mu$ and, at each time $t = 0, 1, 2, \dots$, observes the state $s_t$, chooses an action $a_t \in \mathcal{A}$, receives the reward $r_t = r(s_t, a_t)$ and then observes the next state $s_{t+1} \sim P(\cdot \mid s_t, a_t)$; a history-dependent policy draws $a_t$ from $\pi(\cdot \mid \tau_t)$, where $\tau_t$ is the history up to time $t$; and values are expectations over the random trajectory (paraphrased). The start here is a fixed state $s_0$, the histories record no rewards, and the actions are restricted to the sets $A(s)$.
