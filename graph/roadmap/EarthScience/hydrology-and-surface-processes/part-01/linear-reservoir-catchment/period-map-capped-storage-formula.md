# Closed form of the period map for capped storage

Let $n$ be a positive integer. Let capacity $C$, inflows $Q_i$ and demands $D_i$
for $0 \le i < n$ be nonnegative real volumes in the same unit, with no evaporation
or seepage. Add each inflow and withdraw each demand before spilling any excess. For
any real balance $s \le C$, define

$$
S_0(s) = s, \qquad S_{i+1}(s) = \min\{C, S_i(s) + Q_i - D_i\} \quad (0 \le i < n).
$$

Negative balances are allowed here to record shortfalls and are not reset to zero.
Let $A_t = \sum_{i=0}^{t-1} (D_i - Q_i)$ ($A_0 = 0$) be cumulative net demand, set
$K_0 = 0$ and $K_{i+1} = \max\{0, K_i + D_i - Q_i\}$ for $0 \le i < n$, and write
$U = C - K_n$. Then the period map $F(s) = S_n(s)$ satisfies

$$
F(s) = \min\{s - A_n, U\} \qquad \text{for every real } s \le C.
$$

The same induction proves $S_t(s) = \min\{s - A_t, C - K_t\}$ for all $0 \le t \le n$
and all real $s \le C$, extending the nonnegative-start case without extra hypotheses.

## Depends on

- [Net deficit over a window](../reservoir-storage-capacity-by-the-sequent-peak-m/suffix-deficit-sum.md) starting at step zero
- [Sequent-peak storage deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)

## Proof depends on

- [Spill-capped storage from an arbitrary initial volume](storage-from-an-arbitrary-start.md), for the induction pattern extended from $[0, C]$ to $(-\infty, C]$

## Sources

- Derived here from the [full-start balance](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-eq-capacity-sub-required-storage.md) convention for release and spill.
