# Full disclosure is optimal when the sender can pay the receiver

Modify [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md) so that the outside option $r$ has a general distribution function $G$ on $[0, 1]$ and, after each signal $s$, the Sender offers a transfer $\alpha_s \in \mathbb{R}$ that the Receiver gets if he accepts. The Receiver accepts if and only if $r \le w_s = \mathbb{E}[v \mid s] + \alpha_s$, and the Sender's payoff is $\sum_{s : q_s > 0} q_s\, G(w_s)\, (\mathbb{E}[\pi + v \mid s] - w_s)$. For $y \in \mathbb{R}$ let $\hat U(y) = \max_{w \in \mathbb{R}} (y - w) G(w)$. Then the maximum defining $\hat U$ is attained, $\hat U$ is convex, and the Sender's payoff from any disclosure rule and any transfers is at most $\sum_i p_i \hat U(\pi_i + v_i)$, which full separation attains with a maximizing transfer for each prospect. So full disclosure is optimal for every $G$.

## Proof sketch

If $y \le 0$, any $w < 0$ gives $G(w) = 0$, which is optimal since $(y - w)G(w) \le 0$ for $w \ge 0$. If $y > 0$, only $w \in [0, y]$ can give a positive value, and there $(y - w)G(w)$ is upper semicontinuous, since $G$ is nondecreasing and right-continuous, so it attains its maximum. As a pointwise supremum of the functions $y \mapsto (y - w)G(w)$, which are affine in $y$, $\hat U$ is convex. For any rule and transfers, the payoff from signal $s$ is at most $q_s \hat U(\mathbb{E}[\pi + v \mid s])$, and by Jensen's inequality

$$
\sum_s q_s \hat U(\mathbb{E}[\pi + v \mid s]) \le \sum_i p_i \hat U(\pi_i + v_i).
$$

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

None: the proof uses only convexity of a supremum of affine functions and Jensen's inequality.

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section VIII.C, the optimized payoff (20), footnote 25 (attainment) and Proposition 3 with its proof. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
