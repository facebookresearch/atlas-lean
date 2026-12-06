# Quantitative $O(1/n)$ quadratic-variation decay for $C^1$ paths and FTC recovery

Replacing Brownian motion by any $C^1$ path $f : [0, T] \to \mathbb{R}$ ($T > 0$) on the uniform mesh $t_k = kT/n$ gives $Q_n(f) \le M^2 T^2 / n = O(1/n) \to 0$, collapsing the Itô correction to zero and recovering the classical fundamental theorem of calculus.

Let $T > 0$ and let $f \in C^1([0, T], \mathbb{R})$ with derivative bound $M = \sup_{t \in [0, T]} |f'(t)| < \infty$. For each integer $n \ge 1$, set $t_k = kT/n$ ($0 \le k \le n$) and $\Delta f_k = f(t_{k+1}) - f(t_k)$. By the mean value theorem, $|\Delta f_k| \le M T / n$ for every $0 \le k \le n - 1$, so

$$
Q_n(f) = \sum_{k=0}^{n-1} (\Delta f_k)^2 \le n \left(\frac{MT}{n}\right)^2 = \frac{M^2 T^2}{n} \to 0 \qquad (n \to \infty).
$$

Substituting $Q_n(f) \to 0$ into the discrete telescoping identities forces the left-point, right-point, and midpoint sums for $f \in C^1([0, T], \mathbb{R})$ to share the classical limit

$$
\lim_{n \to \infty} \sum_{k=0}^{n-1} f(t_k)\, \Delta f_k = \lim_{n \to \infty} \sum_{k=0}^{n-1} \frac{f(t_k) + f(t_{k+1})}{2}\, \Delta f_k = \frac{1}{2}\bigl(f(T)^2 - f(0)^2\bigr) = \int_0^T f(t) f'(t)\, dt.
$$

More generally, for any continuous path $f$ of finite total variation $V_0^T(f) < \infty$ and modulus of continuity $\omega_f$, $Q_n(f) \le \omega_f(T/n)\, V_0^T(f) \to 0$, giving the Riemann–Stieltjes identity $\int_0^T f(t)\, df(t) = \frac{1}{2}(f(T)^2 - f(0)^2)$. This hypothesis-removal check shows that the $-\frac{1}{2}T$ term in the Itô integral arises strictly from the non-vanishing quadratic variation of Brownian paths and vanishes under finite variation.

## Depends on

- [Quadratic sums of a continuous function of bounded variation vanish](../../quadratic-variation-of-brownian-motion/tendsto-sum-sq-increments-of-bounded-var.md)
- [Discrete telescoping identities for left-point and midpoint Riemann sums](discrete-ito-stratonovich-telescoping-identities.md)

## Proof depends on

- [Quadratic sums of a continuous function of bounded variation vanish](../../quadratic-variation-of-brownian-motion/tendsto-sum-sq-increments-of-bounded-var.md)
- [Discrete telescoping identities for left-point and midpoint Riemann sums](discrete-ito-stratonovich-telescoping-identities.md)

## Sources

- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer (2016), [Springer](https://link.springer.com/book/10.1007/978-3-319-31089-3), Chapter 4, Proposition 4.10.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter I, Section 4 and Chapter IV, Section 1.
