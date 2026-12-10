# Maximum of the two-dimensional Beukers kernel

The function $f_2(x, y) = \frac{x(1 - x) y(1 - y)}{1 - xy}$, defined on $[0, 1]^2 \setminus \{(1, 1)\}$ and extended continuously by $f_2(1, 1) = 0$, attains its global maximum on $[0, 1]^2$ uniquely at $(x, y) = (\varphi^{-1}, \varphi^{-1})$, where $\varphi = (1 + \sqrt{5})/2$, with maximum value

$$
\max_{(x, y) \in [0, 1]^2} f_2(x, y) = \left(\frac{\sqrt{5} - 1}{2}\right)^5 = \varphi^{-5} = \frac{5\sqrt{5} - 11}{2}.
$$

Near the boundary corner $(1, 1)$, for every $(x, y) \in [0, 1]^2$, writing $a = 1 - x \ge 0$ and $b = 1 - y \ge 0$ gives $1 - xy = a + b - ab \ge \max(a, b)$, hence $0 \le f_2(x, y) \le \min(a, b) \to 0$ as $(x, y) \to (1, 1)$ within $[0, 1]^2$. The kernel also tends to zero in this limit.

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, p. 269.
