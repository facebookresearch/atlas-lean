# U-value of a node

Let $\nu_1$ and $\rho$ be real numbers, let $(H_t, I_t)$, $t \ge 1$, be a sequence of nodes $(h, i)$, $h \ge 0$ and
$1 \le i \le 2^h$, of the infinite binary tree, whose nodes are those of every
[tree of coverings](../trees-of-coverings/tree-of-coverings.md), and $Y_t \in \mathbb R$, $t \ge 1$, a sequence of
rewards, with the [numbers of plays](number-of-plays-below-a-node.md)
$T_{h,i}(n)$ and the [average rewards](average-reward-below-a-node.md) $\hat\mu_{h,i}(n)$ below the nodes. The *U-value*
of a node $(h, i)$ at the end of round $n \ge 0$ is the element of $\mathbb R \cup \{+\infty\}$

$$
U_{h,i}(n) = \hat\mu_{h,i}(n) + \Big(\frac{2 \log n}{T_{h,i}(n)}\Big)^{1/2} + \nu_1 \rho^h
  \quad \text{if } T_{h,i}(n) \ge 1, \qquad U_{h,i}(n) = +\infty \quad \text{otherwise},
$$

where $\log$ is the natural logarithm, which is defined at $n$ as $T_{h,i}(n) \ge 1$ forces $n \ge 1$, and the power
$1/2$ and $\rho^h$ are real powers.

## Remarks

As $h$ is a natural number, $\rho^h$ is the $h$-th power of $\rho$. The source takes $\nu_1 > 0$, $0 < \rho < 1$ and the
rewards in $[0, 1]$, a special case. In the formal statement, the nodes and the rewards of the rounds $1, \dots, n$ are
given as finite sequences, rounds and indices are counted from $0$ (the node $(h, i)$ is stored as $(h, i - 1)$, and its
depth is $h$), and the U-value lies in the extended real line $[-\infty, +\infty]$, whose top element is $+\infty$; it
is never $-\infty$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, equation (3).
