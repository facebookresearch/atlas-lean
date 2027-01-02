# Fixed points of the period map for capped storage

In the setting of the [closed form of the period map](period-map-capped-storage-formula.md),
let $n \ge 1$, $C, Q_i, D_i \ge 0$ ($0 \le i < n$), $A_n = \sum_{i=0}^{n-1}(D_i - Q_i)$,
$K_0 = 0$, $K_{i+1} = \max\{0, K_i + D_i - Q_i\}$, and $U = C - K_n$. Consider the
period map $F(s) = S_n(s)$ acting on $(-\infty, C]$.

Since $K_n \ge 0$, we have $U \le C$, and the fixed points of $F$ in $(-\infty, C]$
are exactly

$$
\{s \le C : F(s) = s\} =
\begin{cases}
\varnothing & \text{if } A_n > 0, \\
\{U\} & \text{if } A_n < 0, \\
(-\infty, U] & \text{if } A_n = 0.
\end{cases}
$$

This tests only the endpoint $S_n(s) = s$. A fixed point need not maintain nonnegative
storage at intermediate steps $0 < t < n$, and $U$ itself may be negative.

## Depends on

- [Net deficit over a window](../reservoir-storage-capacity-by-the-sequent-peak-m/suffix-deficit-sum.md) starting at step zero
- [Sequent-peak storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)
- [Fixed points of a self-map](../../../../Dynamics/topological-symbolic-dynamics/actions-orbits-and-limit-sets/fixed-points-of-a-self-map/the-points-left-unchanged.md)

## Proof depends on

- [Closed form of the period map for capped storage](period-map-capped-storage-formula.md)
- [Nonnegativity of the storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at-nonneg.md)

## Sources

- Derived here from the closed-form period map and the [full-start balance](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-eq-capacity-sub-required-storage.md).
