# Banach contraction principle

A contracting map of a nonempty complete metric space, one with $\operatorname{dist}(f(x), f(y)) \le K \operatorname{dist}(x, y)$ for all $x, y$ and some constant $K < 1$, has exactly one fixed point, and the iterates of every starting point converge to it geometrically fast.

## Idea

The iterates $x_n = f^{n}(x_0)$ satisfy

$$\operatorname{dist}(x_{n+1}, x_n) \le K^{n} \operatorname{dist}(x_1, x_0),$$

so they form a Cauchy sequence, which converges by completeness; continuity of $f$ makes the limit a fixed point, and two fixed points $x, y$ would satisfy $\operatorname{dist}(x, y) \le K \operatorname{dist}(x, y)$, forcing $x = y$. Summing the geometric series gives the error bound $K^{n} \operatorname{dist}(x_0, x_1)/(1 - K)$. The principle proves the Picard–Lindelöf theorem and the inverse function theorem, and in economics Blackwell's monotonicity and discounting conditions supply the contraction step in proofs that Bellman equations with discounting have unique solutions.

## Statements

- [Banach's fixed-point theorem: existence](fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](fixed-point-unique.md)
- [Iterates of a contracting map converge to its fixed point](tendsto-iterate-fixed-point.md)
