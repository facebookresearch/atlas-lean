# Water-filling is optimal

Let $\iota$ be a finite set of modes with gains $\lambda_i \ge 0$, let $P \in \mathbb{R}$, and let $\nu$ be a level whose [water-level sum](water-level-sum.md) is $P$, that is $\sum_{i : \lambda_i > 0} \max(\nu - 1/\lambda_i, 0) = P$. Then the [water-filling allocation](water-filling.md) $w(\nu)$ is an [admissible power allocation](power-feasible.md) for the budget $P$, and

$$R_\lambda(q) \le R_\lambda(w(\nu))$$

for every admissible power allocation $q$ for the budget $P$, where $R_\lambda(p) = \sum_i \log(1 + \lambda_i p_i) / (2 \log 2)$ is the [sum rate in bits](sum-rate-bits.md).

No sign condition on $P$ is needed. The usual setting $P > 0$ (where $\nu > 0$) is a special case.
