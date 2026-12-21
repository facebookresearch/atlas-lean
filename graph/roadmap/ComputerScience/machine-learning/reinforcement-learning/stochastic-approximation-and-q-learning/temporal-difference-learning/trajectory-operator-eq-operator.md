# The V-trace operator is the series of the expectations at each time

Let $M$ be a Markov
decision process with a finite set of states $X$, a finite set of actions $A$, real rewards
$r(x, a)$ and transition probabilities $p(y \mid x, a)$ that are nonnegative and sum to $1$ over
$y$, let $0 \le \gamma < 1$, let $\pi$ and $\mu$ be stochastic policies and let
$\bar\rho \ge \bar c \ge 0$. For every $V : X \to \mathbb{R}$ and $x \in X$, the expectation of the
series along the infinite trajectory that $\mu$ generates is the series of the expectations over
the histories of $t + 1$ transitions:

$$
\mathbb{E}_\mu\Bigl[\sum_{t \ge 0} \gamma^t (c_0 \cdots c_{t-1}) \rho_t
  \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr) \Bigm| x_0 = x\Bigr]
= \sum_{t \ge 0} \gamma^t \, \mathbb{E}_\mu\bigl[(c_0 \cdots c_{t-1}) \rho_t
  \bigl(r_t + \gamma V(x_{t+1}) - V(x_t)\bigr) \bigm| x_0 = x\bigr].
$$

In Lean, both sides carry the term $V(x)$: `trajectoryOperator P M hM π μ V x` is the left side and
`operator P M hM π μ V x` the right side.
