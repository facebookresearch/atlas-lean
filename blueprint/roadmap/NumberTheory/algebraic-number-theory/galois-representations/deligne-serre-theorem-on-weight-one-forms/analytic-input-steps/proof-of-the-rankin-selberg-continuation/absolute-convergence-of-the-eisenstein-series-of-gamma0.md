# Absolute convergence of the Eisenstein series of Γ₀(N)

Let $N \ge 1$. For $z = x + iy$ in the upper half-plane and $s \in \mathbb{C}$ with $\sigma = \operatorname{Re}(s) > 1$, the series

$$E_N(z, s) = y^s + \sum_{c > 0,\ N \mid c} \ \sum_{d \in \mathbb{Z},\ (c, d) = 1} \frac{y^s}{|cz + d|^{2s}}$$

- converges absolutely;
- converges uniformly for $z$ in a compact subset $K$ of the upper half-plane and $\sigma_0 \le \operatorname{Re}(s) \le \sigma_1$,
  $\sigma_0 > 1$;
- satisfies $|E_N(z, s)| \le |E_N(z, \sigma)| \le |Z(z, \sigma)|$ with $Z(z, \sigma) = \sum_{(m, n) \ne (0, 0)} y^\sigma |m + n z|^{-2\sigma}$,
  where $E_N(z, \sigma)$ and $Z(z, \sigma)$ are nonnegative real numbers;
- is continuous in $z$ and holomorphic in $s$ on $\operatorname{Re}(s) > 1$.

## Sources

- H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture 22 (notes by B. Mirza): the
  series $E_r(z, s)$ "converges absolutely (and uniformly on compact sets) when $\operatorname{Re}(s) > 1 - r/2$"; the case
  $r = 0$ is level one, and the series over the pairs with $N \mid c$ is a part of it.
