# Fiat–Naor time–space trade-offs for inverting any function

Fiat and Naor gave the first rigorous time–space trade-off for inverting arbitrary functions: with $S$ words of advice and $T$ evaluations one can invert any $f$ on $[N]$ whenever $T S^3$ is about $N^3$.

**Theorem (Fiat–Naor, 2000).** For every function $f : [N] \to [N]$ and all $S, T \ge 1$ with $T \cdot S^3 \ge N^3 \cdot \mathrm{polylog}(N)$, there is a preprocessing algorithm that outputs an advice data structure of $S$ words of $O(\log N)$ bits, and a randomized query algorithm that, given the advice and oracle access to $f$, inverts $f$ on every point $y$ in the image of $f$ (finds some $x$ with $f(x) = y$) with probability at least $1 - 1/N$ using $T$ evaluations of $f$. If $f$ has collision probability $\Pr_{x,x'}[f(x) = f(x')] \le c/N$, the requirement improves to $T \cdot S^2 \ge N^2 \cdot \mathrm{polylog}(N)$, matching Hellman's heuristic trade-off.

## Expansion

Hellman's tables fail for functions with high in-degree because chains merge. Fiat and Naor first store explicitly the preimages of the $S$ most frequent images, removing the high in-degree part, and then use Hellman-style chains on the remaining function, composed with $k$-wise independent re-randomization functions so that chains behave as for a random function. A counting argument bounds the coverage of the chains and the cost of false alarms.

Key unstated prerequisites needed before this node is ready for formalization:

- Hellman tables and chain-based inversion with preprocessing.
- $k$-wise independent hash families for re-randomization.
- Advice-based (non-uniform) algorithms and the preprocessing model.

## Depends on

- [Hellman and rainbow tables for time-memory trade-off inversion](hellman-and-rainbow-tables.md)

## Proof depends on

- [Hellman and rainbow tables for time-memory trade-off inversion](hellman-and-rainbow-tables.md)

## Sources

- A. Fiat and M. Naor, "Rigorous time/space trade-offs for inverting functions", SIAM J. Comput. 29(3) (2000), 790–803, [https://doi.org/10.1137/s0097539795280512](https://doi.org/10.1137/s0097539795280512) (the theorems for arbitrary functions and for functions with low collision probability).
