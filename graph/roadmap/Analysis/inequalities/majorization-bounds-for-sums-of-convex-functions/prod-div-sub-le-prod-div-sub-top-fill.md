# Top-filling bound for products of $p/(p - m)$ over capped loads

Let $p > 0$, let $n$ be a natural number and let $a_v$, $w_v$ and $c_v$ be reals for the levels
$v = 0, \dots, n - 1$, such that $a_v$, $w_v$ and $w_v c_v$ are nondecreasing in $v$, and
$w_v \ge 0$ and $a_v + w_v c_v < p$ for every level $v$. A profile $s$ puts a real $s_v$ on each
level $v$; its load at level $v$ is $m_v = a_v + w_v s_v$, and $c_v$ is the cap of level $v$.
For a real budget $Q$, the top-filled profile $t$ fills the levels from the top down, each level
taking the smaller of its cap and what is left of the budget:

$$t_v = \min\Big(c_v,\ Q - \sum_{u = v + 1}^{n - 1} t_u\Big) \qquad (v = n - 1, \dots, 0).$$

Then every profile $s$ with $0 \le s_v \le c_v$ for every level $v$ and
$\sum_{v = 0}^{n - 1} s_v \le Q$ satisfies

$$\prod_{v = 0}^{n - 1} \frac{p}{p - (a_v + w_v s_v)} \le \prod_{v = 0}^{n - 1} \frac{p}{p - (a_v + w_v t_v)}.$$

For $n = 0$ both sides are $1$.

This consequence of the weak majorization inequality of Tomić and Weyl is formalized here.
