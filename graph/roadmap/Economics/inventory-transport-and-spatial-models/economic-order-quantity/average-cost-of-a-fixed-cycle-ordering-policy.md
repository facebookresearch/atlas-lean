# Average ordering and holding cost of a fixed-cycle ordering policy

Let demand for a single item occur continuously at a constant rate $\lambda > 0$ over an infinite horizon. Each order costs a fixed amount $K > 0$, whatever its size, and holding one unit in stock for one unit of time costs $h > 0$. Orders arrive instantaneously and no shortages are allowed. Fix a cycle length $T > 0$ and order $Q = \lambda T$ units at each of the times $0, T, 2T, \dots$, when the stock has just reached zero. Then the stock at time $kT + t$, for every integer $k \ge 0$ and $0 \le t < T$, is $I(kT + t) = \lambda(T - t)$, its average over a cycle is

$$
\frac{1}{T}\int_0^T I(t)\,dt = \frac{\lambda T}{2},
$$

and the average ordering and holding cost per unit time is

$$
a(T) = \frac{K}{T} + \frac{h\lambda T}{2}.
$$

## Depends on

- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) for the average stock over a cycle.

## Proof depends on

- [Integral quadratic](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-quadratic.md), with $A = \lambda T$, $B = -\lambda$ and $C = 0$, for the average stock over a cycle: on $[0, T)$ the stock equals the affine function $t \mapsto \lambda(T - t)$, whose integral from $0$ to $T$ is $\lambda T^2/2$. The reset to $\lambda T$ at $t = T$ changes the integrand at a single point, which does not change the integral.

## Remarks

The source's claims beyond the statement above. A purchase cost $c$ per unit adds the constant $c\lambda$ to the average cost, which does not depend on $T$, so $a(T)$ is the part of the average cost that the choice of $T$ affects (§1, after equation (1), p. 2). The source derives $a(T)$ for a finite production rate $\mu \ge \lambda$, where the cost is $K/T + h\lambda(1 - \lambda/\mu)T/2$, and obtains the statement above as the infinite-rate case $\lambda/\mu = 0$ (§1, equation (1), and §1.1, p. 3).

## Sources

- G. Gallego, [*IEOR 4000: Production Management, Lecture 2*](https://www.columbia.edu/~gmg2/4000/pdf/lect_02.pdf), lecture notes, Columbia University, September 9, 2004, §1, pp. 1–2 (assumptions, cycles of equal length starting and ending with zero stock, average inventory, and equation (1)), §1.1, p. 3 (the order case as zero production-rate ratio), and §1.3, p. 5 (no backorders allowed in this case).
