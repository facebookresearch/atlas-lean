# Product of a causal trace along a trajectory

Let $X$ and $A$ be sets of states and
actions, not necessarily finite or nonempty, and let $c$ be a causal trace. For $t \ge 0$, a
history $h_t = (x_0, a_0, \dots, x_t)$ of length $t$ and an action $a_t \in A$, the product of $c$
along the trajectory $(x_0, a_0, \dots, x_t, a_t)$ is

$$\prod_{s=1}^t c_s(a_s, h_s),$$

where $h_s = (x_0, a_0, \dots, x_s)$ is the prefix of $h_t$ of length $s$; it equals $1$ for
$t = 0$, and the initial action $a_0$ carries no coefficient.

In Lean it is `c.traceProd t h a`, with `h : History X A t` and `a` the action $a_t$;
`traceProd_zero` and `traceProd_succ` give its two equations, and `traceProd_nonneg` its sign.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2, Section 2 (p. 3): its operator uses the products of the traces, the empty product for $t = 0$ being $1$.
