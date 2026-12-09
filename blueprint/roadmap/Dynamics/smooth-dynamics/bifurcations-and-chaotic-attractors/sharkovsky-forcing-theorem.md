# Sharkovsky forcing theorem

Let `$I \subseteq \mathbb{R}$` be a nondegenerate interval and let `$f : I \to I$` be continuous. If `$f$` has a periodic point of minimal period `$m \in \mathbb{Z}_{\ge 1}$`, then for every positive integer `$n$` with `$m \succ_S n$` in the Sharkovsky order, `$f$` also has a periodic point of minimal period `$n$`.

## Statement

For a continuous self-map $f : I \to I$ of a nondegenerate interval $I \subseteq \mathbb{R}$ (bounded or unbounded), write $P(f) \subseteq \mathbb{Z}_{\ge 1}$ for the set of **minimal** (least) positive periods of periodic points of $f$:

$$
P(f) = \bigl\{m \in \mathbb{Z}_{\ge 1} : \exists x \in I,\; f^m(x) = x \text{ and } f^k(x) \ne x \text{ for } 1 \le k < m\bigr\}.
$$

If $m \in P(f)$ and $m \succ_S n$, then $n \in P(f)$. In particular:

1. Taking $m = 3$ recovers the period-forcing part of the Li–Yorke theorem ($3 \in P(f) \implies P(f) = \mathbb{Z}_{\ge 1}$).
2. If $P(f)$ is finite and nonempty (nonemptiness is automatic when $I$ is compact), then $P(f) = \{1, 2, 4, \dots, 2^k\}$ for some integer $k \ge 0$.

No differentiability, monotonicity, or invertibility of $f$ is required.

## Proof idea

Let $[a, b] \subseteq I$ be the compact convex hull of the $m$-cycle, and work with covering relations among the $m - 1$ elementary closed subintervals formed by partitioning $[a, b]$ at the $m$ orbit points (noting $f([a, b])$ need not stay inside $[a, b]$). Form the Markov transition digraph on these subintervals, with $J_r \to J_s$ whenever $f(J_r) \supseteq J_s$. By the intermediate value theorem, every closed loop of length $n$ in this digraph produces a fixed point of $f^n$; choosing a non-repetitive loop of minimal period $n$ (first proving the odd-period case $p \succ_S n$ for $p \ge 3$ odd via Stefan orbits, then passing to even periods via $f^2$) yields a point of minimal period $n$.

## Expansion

Statement prerequisites:

- [Sharkovsky order on the positive integers](sharkovsky-order.md)

Proof prerequisites:

- [Sharkovsky order on the positive integers](sharkovsky-order.md)
- [Li–Yorke theorem: period three implies all periods](../../low-dimensional-dynamics/li-yorke-period-three-implies-periods.md)

## Sources

- A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the line into itself", *Ukrainskiĭ Mat. Zh.* 16 (1964), no. 1, 61–71; English translation in [*International Journal of Bifurcation and Chaos* 5 (1995), 1263–1273](https://doi.org/10.1142/S0218127495000934).
- K. Burns and B. Hasselblatt, ["The Sharkovsky Theorem: A Natural Direct Proof"](https://doi.org/10.4169/amer.math.monthly.118.03.229), *American Mathematical Monthly* 118 (2011), no. 3, 229–244, Theorem 1.1.
- L. Alsedà, J. Llibre, and M. Misiurewicz, [*Combinatorial Dynamics and Entropy in Dimension One*](https://doi.org/10.1142/4205), 2nd ed., World Scientific, 2000, Chapter 1, Theorem 1.1.1.
