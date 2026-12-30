# Finite speed of propagation and domain of dependence for the wave equation

Solutions of the wave equation $u_{tt} - c^2 \Delta u = 0$ propagate disturbances at speed at most $c$: the solution at $(x_0, t_0)$ depends only on initial data in the closed ball $\overline{B}(x_0, c t_0)$.

Let $n \in \mathbb{N}$ (dropping $n \ge 1$ is derived here), let $c > 0$, and let $u \in C^2(\mathbb{R}^n \times [0, \infty))$ solve $u_{tt} - c^2 \Delta u = 0$ in $\mathbb{R}^n \times (0, \infty)$. Fix $(x_0, t_0) \in \mathbb{R}^n \times (0, \infty)$ and define the local energy on the shrinking ball $B(t) = B(x_0, c(t_0 - t))$ for $0 \le t < t_0$ by

$$
e(t) = \frac{1}{2} \int_{B(t)} \bigl( u_t(x, t)^2 + c^2 |\nabla u(x, t)|^2 \bigr)\,dx.
$$

Then $e'(t) \le 0$ for every $0 < t < t_0$, so $e(t) \le e(0)$ for all $t \in [0, t_0)$. Consequently, if $u(\cdot, 0) = 0$ and $u_t(\cdot, 0) = 0$ on $B(x_0, c t_0)$, then $u \equiv 0$ throughout the backward characteristic cone

$$
C(x_0, t_0) = \bigl\{ (x, t) \in \mathbb{R}^n \times [0, t_0] : |x - x_0| \le c (t_0 - t) \bigr\}.
$$

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 2.4.3, Theorem 6 (Finite propagation speed), pp. 83–84, and Section 7.2.4, Theorem 6, p. 414.
