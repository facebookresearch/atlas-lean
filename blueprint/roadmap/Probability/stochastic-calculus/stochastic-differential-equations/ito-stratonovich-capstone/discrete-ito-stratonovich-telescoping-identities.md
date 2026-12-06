# Discrete telescoping identities for left-point and midpoint Riemann sums

For any real-valued function $x : [0, T] \to \mathbb{R}$ and any partition $0 = t_0 < t_1 < \dots < t_n = T$ ($n \ge 1$), the left-point, right-point, and trapezoidal midpoint Riemann–Stieltjes sums of $x$ against itself satisfy exact algebraic telescoping identities controlled by the quadratic sum $Q_\pi(x)$.

Let $T > 0$, let $\pi = (0 = t_0 < t_1 < \dots < t_n = T)$ be a partition of $[0, T]$ with $n \ge 1$, and let $x : [0, T] \to \mathbb{R}$ be any function. Put $\Delta x_k = x(t_{k+1}) - x(t_k)$ and

$$
Q_\pi(x) = \sum_{k=0}^{n-1} (\Delta x_k)^2.
$$

Then the algebraic identity $2 a (b - a) = (b^2 - a^2) - (b - a)^2$ and its mirror $2 b (b - a) = (b^2 - a^2) + (b - a)^2$ sum telescopically over $0 \le k \le n - 1$ to yield:

$$
\sum_{k=0}^{n-1} x(t_k)\, \Delta x_k = \frac{1}{2}\bigl(x(T)^2 - x(0)^2\bigr) - \frac{1}{2} Q_\pi(x),
$$

$$
\sum_{k=0}^{n-1} x(t_{k+1})\, \Delta x_k = \frac{1}{2}\bigl(x(T)^2 - x(0)^2\bigr) + \frac{1}{2} Q_\pi(x),
$$

and averaging the two gives the exact Stratonovich trapezoidal sum

$$
\sum_{k=0}^{n-1} \frac{x(t_k) + x(t_{k+1})}{2}\, \Delta x_k = \frac{1}{2}\bigl(x(T)^2 - x(0)^2\bigr),
$$

in which $Q_\pi(x)$ cancels identically without any regularity assumption on $x$. When $x(0) = 0$, the right-hand sides simplify to $\frac{1}{2}x(T)^2 - \frac{1}{2}Q_\pi(x)$, $\frac{1}{2}x(T)^2 + \frac{1}{2}Q_\pi(x)$, and $\frac{1}{2}x(T)^2$ respectively.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.2, Remark 3.2.8.
- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer (2016), [Springer](https://link.springer.com/book/10.1007/978-3-319-31089-3), Chapter 5, Section 5.1.
