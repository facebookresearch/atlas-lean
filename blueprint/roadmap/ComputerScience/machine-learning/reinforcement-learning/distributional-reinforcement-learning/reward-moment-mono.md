# Reward moments of a reward–transition kernel increase with the order

Let
$\mathsf{p}$ be a reward–transition kernel with states $\mathcal{X}$ and actions $\mathcal{A}$,
and let $p$ and $q$ be real numbers with $0 < p \le q$. Then $M_p \le M_q$ in $[0, \infty]$. In
particular $M_1 \le M_q$ for every $q \ge 1$, with no finiteness assumption on $M_q$; so
$M_q < \infty$ gives $M_1 \le M_q < \infty$. For each pair $(x, a)$ this is Jensen's inequality
for the probability measure $\mathsf{p}(\cdot \mid x, a)$ and the convex function
$t \mapsto t^{q/p}$ on $[0, \infty)$.

## Sources

- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Sections 3.2 and 3.3, take the reward in a space of distributions with bounded moments; neither cited source states this result.
