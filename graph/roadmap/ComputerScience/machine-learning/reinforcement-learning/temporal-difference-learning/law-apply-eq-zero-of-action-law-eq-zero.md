# A history-dependent policy never takes an action of probability zero

Let $M$ be a
Markov decision process with finite sets of states $X$ and actions $A$ and transition
probabilities $P$ (nonnegative, summing to $1$ over the next states), with sets $A(x)$ of available
actions, let $p$ be a history-dependent randomized policy and let $x_0$ be an initial state. For
every $t \ge 0$, every history $h_t$ of length $t$, every action $b$ and every state $y$, if
$p(b \mid h_t) = 0$, then the law of the histories of $p$ from $x_0$ gives mass $0$ to the history
$(h_t, b, y)$ of length $t + 1$.

In Lean the law is `HistoryPolicy.law M hM p x₀`, for the stochastic Markov decision process `M`
(`hM : M.Stochastic`), and the hypothesis is `p.actionLaw t h b = 0`.
