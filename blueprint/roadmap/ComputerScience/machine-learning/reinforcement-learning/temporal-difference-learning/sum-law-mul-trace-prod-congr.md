# The values of a trace at actions of behaviour probability zero do not matter

Let $M$ be
a Markov decision process with finite sets of states $X$ and actions $A$ and transition
probabilities $P$ (nonnegative, summing to $1$ over the next states), every action available in
every state, let $\mu$ be a stochastic policy, and let $p$ be a history-dependent randomized policy
that draws its action from $\mu(\cdot \mid x_s)$ at every time $s \ge 1$, whatever it does at time
$0$. Let $c$ and $c'$ be causal traces with $c_s(b, h_s) = c'_s(b, h_s)$ for every $s \ge 1$, every
history $h_s$ of length $s$ with last state $x_s$, and every action $b$ with
$\mu(b \mid x_s) > 0$. Then, for every initial state $x_0$, every $t \ge 0$ and every real function
$g$ of the histories of length $t + 1$,

$$\mathbb E\Bigl[\Bigl(\prod_{s=1}^t c_s\Bigr) g\Bigr]
  = \mathbb E\Bigl[\Bigl(\prod_{s=1}^t c'_s\Bigr) g\Bigr],$$

the expectations being under the law of the histories of length $t + 1$ of $p$ from $x_0$, with
$\prod_{s=1}^t c_s$ the product of $c$ along the trajectory $(x_0, a_0, \dots, x_t, a_t)$.

In Lean the expectations are the finite sums over `History X A (t + 1)` of the law
`HistoryPolicy.law M hM p x₀ (t + 1)` times `c.traceProd t q.1 q.2.1 * g q`.
