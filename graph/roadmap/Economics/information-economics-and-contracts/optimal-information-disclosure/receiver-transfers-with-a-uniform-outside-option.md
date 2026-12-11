# Receiver transfers with a uniform outside option

In the setting of [full disclosure with receiver transfers](full-disclosure-is-optimal-with-receiver-transfers.md), let $G(w) = w$ on $[0, 1]$. Then

$$
\hat U(y) = \begin{cases} 0 & \text{if } y < 0, \\ y^2 / 4 & \text{if } 0 \le y \le 2, \\ y - 1 & \text{if } y > 2, \end{cases}
$$

and for two prospects $i \ne j$ with joint surpluses $y_i = \pi_i + v_i$ and $y_j = \pi_j + v_j$, pooling them into one signal with a common transfer gives the Sender the same maximal payoff as revealing them separately if $y_i, y_j \le 0$, or $y_i, y_j \ge 2$, or $y_i = y_j$; otherwise revealing them separately gives a strictly higher maximal payoff.

## Proof sketch

On $[0, 1]$ the function $(y - w)w$ is maximized at $w = y/2$ when $0 \le y \le 2$, at $w = 1$ when $y > 2$, and for $y < 0$ the best is $G(w) = 0$; for $w > 1$, $G(w) = 1$ and $(y - w)$ only decreases. So $\hat U$ is as displayed: $0$ on $(-\infty, 0]$, strictly convex on $[0, 2]$ and affine on $[2, \infty)$, with matching values and slopes at $0$ and $2$. Separate revelation gives $p_i \hat U(y_i) + p_j \hat U(y_j)$ and pooling gives $(p_i + p_j)\hat U(\bar y)$ with $\bar y$ the weighted mean; the first is at least the second by convexity, with equality exactly when $\hat U$ is affine on the segment between $y_i$ and $y_j$, which happens in the three cases listed.

## Depends on

- [Full disclosure is optimal when the sender can pay the receiver](full-disclosure-is-optimal-with-receiver-transfers.md)

## Proof depends on

- [Full disclosure is optimal when the sender can pay the receiver](full-disclosure-is-optimal-with-receiver-transfers.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section VIII.C, Example 4. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
