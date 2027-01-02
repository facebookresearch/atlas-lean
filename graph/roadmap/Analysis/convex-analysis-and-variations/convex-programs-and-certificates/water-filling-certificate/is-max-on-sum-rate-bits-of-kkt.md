# Sufficient condition for a maximizer of the sum rate

Let $\iota$ be a finite set of modes with gains $\lambda_i \ge 0$, let $\nu, P \in \mathbb{R}$, and let $p : \iota \to \mathbb{R}$ satisfy $1 + \lambda_i p_i > 0$ for every $i$ and $P \le \sum_{i} p_i$. Suppose that every mode $i$ satisfies

$$\frac{\lambda_i}{1 + \lambda_i p_i} \le \frac{1}{\nu}, \quad \text{with equality if } p_i > 0.$$

Then $R_\lambda(q) \le R_\lambda(p)$ for every [admissible power allocation](power-feasible.md) $q$ for the budget $P$ (that is, $q_i \ge 0$ for every $i$ and $\sum_i q_i \le P$), where $R_\lambda$ is the [sum rate in bits](sum-rate-bits.md).

The usual setting, with $\nu > 0$, $p_i \ge 0$ for every $i$ and $\sum_i p_i = P$, is a special case. No sign condition on $\nu$ is needed.
