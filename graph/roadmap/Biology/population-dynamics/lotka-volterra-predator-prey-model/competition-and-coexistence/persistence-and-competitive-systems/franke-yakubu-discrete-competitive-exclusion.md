# Franke-Yakubu mutual exclusion versus coexistence for discrete competitive systems

In discrete-time two-species competition with decreasing fitness functions, a non-invadable boundary attractor with no interior fixed point excludes the competitor, while mutual invasibility gives persistence.

Let $x_{t+1} = x_tf(x_t, y_t)$, $y_{t+1} = y_tg(x_t, y_t)$ on $\mathbb{R}^2_+$, with $f, g$ continuous, positive and strictly decreasing in each variable, $x \mapsto xf(x, 0)$ having a globally attracting fixed point $\bar x > 0$ on $(0, \infty)$ and $y \mapsto yg(0, y)$ a globally attracting fixed point $\bar y > 0$.

**Theorem (Franke and Yakubu, 1991).** If the system has no fixed point in $(0, \infty)^2$, $g(\bar x, 0) < 1$ and $f(0, \bar y) > 1$, then every orbit with $x_0 > 0$ converges to $(\bar x, 0)$; if $g(\bar x, 0) > 1$ and $f(0, \bar y) > 1$, the system is uniformly persistent:

$$
g(\bar x, 0) > 1,\ f(0, \bar y) > 1 \implies \liminf_{t \to \infty}\min(x_t, y_t) \ge \varepsilon > 0.
$$

## Depends on

None.

## Proof depends on

- [Hofbauer-So uniform persistence and repellor theorem for maps](hofbauer-so-uniform-persistence-for-maps.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Discrete competition models with decreasing per-capita fitness.
2. Invasion criteria at the boundary fixed points and the role of interior fixed points.
3. Proof of exclusion by monotone comparison and of persistence by the repellor theorem for maps.

## Sources

- [J. E. Franke and A.-A. Yakubu, *Mutual exclusion versus coexistence for discrete competitive systems*, J. Math. Biol. 30 (1991), 161-168](https://doi.org/10.1007/BF00160333)
