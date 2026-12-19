# The optimal order interval and the economic order quantity

Let $K, h, \lambda > 0$, and let

$$
a(T) = \frac{K}{T} + \frac{h\lambda T}{2}, \qquad T > 0,
$$

be the [average ordering and holding cost of the fixed-cycle ordering policy](average-cost-of-a-fixed-cycle-ordering-policy.md) with cycle length $T$, setup cost $K$, holding cost rate $h$ and demand rate $\lambda$. Then $a$ is convex on $(0, \infty)$, and its minimum over $T > 0$ is attained at the order interval

$$
T^\star = \sqrt{\frac{2K}{h\lambda}}.
$$

The corresponding order quantity, the economic order quantity, is

$$
Q^\star = \lambda T^\star = \sqrt{\frac{2K\lambda}{h}},
$$

and the minimal average cost is $a(T^\star) = \sqrt{2Kh\lambda}$.

## Depends on

- [Average ordering and holding cost of a fixed-cycle ordering policy](average-cost-of-a-fixed-cycle-ordering-policy.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Positive semidefinite Hessian implies convexity](../../../Analysis/convex-analysis-and-variations/convex-functions/second-order-condition-for-convexity/convex-on-of-hessian-nonneg.md), for $a''(T) = 2K/T^3 > 0$.
- [Stationary points of convex functions are global minimizers](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-of-has-fderiv-at-eq-zero.md), at the zero $T^\star$ of $a'(T) = -K/T^2 + h\lambda/2$.

## Remarks

The source's claims beyond the statement above. Writing $e(x) = (x + 1/x)/2$, the average cost satisfies $a(T) = a(T^\star)\,e(T/T^\star)$, and $e(x) \ge 1$ for every $x > 0$, with its minimum at $x = 1$ (§1.2, equation (8), p. 4). The optimal cost per cycle, $a(T^\star)\,T^\star$, equals $2K$ (§1.3, equation (13), p. 5). With a finite production rate $\mu > \lambda$ the optimal interval becomes $\sqrt{2K/(h\lambda)}\,\sqrt{1/(1 - \lambda/\mu)}$ and the minimal cost $\sqrt{2Kh\lambda}\,\sqrt{1 - \lambda/\mu}$ (§1, equations (2) to (4), p. 2).

## Sources

- G. Gallego, [*IEOR 4000: Production Management, Lecture 2*](https://www.columbia.edu/~gmg2/4000/pdf/lect_02.pdf), lecture notes, Columbia University, September 9, 2004, §1, p. 2 (first-order condition and convexity of $a$ from the sign of its second derivative), and §1.1, equations (5) to (7), p. 3 (optimal order interval, economic order quantity and optimal average cost).
