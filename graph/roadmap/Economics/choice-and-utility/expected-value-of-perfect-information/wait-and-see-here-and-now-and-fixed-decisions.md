# Wait-and-see, here-and-now and fixed decisions

Let $X$ be a finite nonempty set of feasible decisions common to all scenarios. For a finite index set $\Omega$, take scenarios $s_\omega\in\mathbb R^d$ and weights $p_\omega\ge 0$, allowing an empty index set or all weights zero. For a real objective $C:X\times\mathbb R^d\to\mathbb R$, put $m=\sum_\omega p_\omega s_\omega$ and $J(x)=\sum_\omega p_\omega C(x,s_\omega)$, with no normalization.

For minimization, the wait-and-see and here-and-now values are

$$
W=\sum_\omega p_\omega\min_{x\in X} C(x,s_\omega),\qquad H=\min_{x\in X}J(x).
$$

Then $W\le H\le J(x)$ for every $x\in X$, with $H-W\ge 0$ and $J(x)-H\ge 0$ for every minimizer $x$ of $C(\cdot,m)$ on $X$.

For maximization, define $W,H$ using maxima instead. Then $J(x)\le H\le W$ for every $x\in X$, with $W-H\ge 0$ and $H-J(x)\ge 0$ for every maximizer $x$ of $C(\cdot,m)$ on $X$. When the weights sum to one, the two gaps in each case are the expected value of perfect information and the value of the stochastic solution, respectively.

## Sources

- J. R. Birge and F. Louveaux, *Introduction to Stochastic Programming*, Springer, Chapter 4 (The Value of Information and the Stochastic Solution), publisher preview, §4.1, equations (1.2)–(1.3), <https://page-one.springer.com/pdf/preview/10.1007/0-387-22618-4_4>. The source uses a probability distribution (not read; unverified). The comparisons for arbitrary nonnegative weights on a fixed finite feasible set are proved here.
