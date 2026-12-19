# Water-filling solves the finite parallel Gaussian power allocation problem

Let $\iota$ be a finite set of modes with gains $\lambda_i \ge 0$, and let $P \ge 0$. Then there is an [admissible power allocation](power-feasible.md) $p$ for the budget $P$ ($p_i \ge 0$ for every $i$ and $\sum_i p_i \le P$) such that:

1. $R_\lambda(q) \le R_\lambda(p)$ for every admissible power allocation $q$ for the budget $P$, where $R_\lambda(q) = \sum_i \log(1 + \lambda_i q_i) / (2 \log 2)$ is the [sum rate in bits](sum-rate-bits.md);
2. $p_i = 0$ for every mode with $\lambda_i = 0$;
3. if $P > 0$ and $\lambda_i > 0$ for some $i$, then there is a level $\nu > 0$ with $\sum_{i : \lambda_i > 0} \max(\nu - 1/\lambda_i, 0) = P$ such that $p$ is the [water-filling allocation](water-filling.md) at level $\nu$ and every mode $i$ satisfies $\lambda_i / (1 + \lambda_i p_i) \le 1/\nu$, with equality if $p_i > 0$;
4. if $P = 0$ or $\lambda_i = 0$ for every $i$, then $p = 0$.
