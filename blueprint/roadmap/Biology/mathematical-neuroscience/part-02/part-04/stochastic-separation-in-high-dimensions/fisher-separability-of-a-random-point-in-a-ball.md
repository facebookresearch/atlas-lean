# Fisher separability of a random point in a ball

This page asks how likely it is that a random point of the $n$-dimensional unit ball can be separated from a fixed finite set of points in the ball by Fisher's linear discriminant. The point is drawn from a distribution whose density is not too concentrated, and the set may be exponentially large in $n$.

**Setting.** Let $(\cdot, \cdot)$ be the standard inner product on $\mathbb{R}^n$ and $0 < \alpha < 1$. A point $x$ is Fisher-separable from a finite set $Y$ with threshold $\alpha$ if $(x, y) \le \alpha\, (x, x)$ for all $y \in Y$. Here $B^n$ is the unit ball of $\mathbb{R}^n$ and $V(B^n)$ is its volume. $|Y|$ is the number of points of $Y$, and $b$ is a constant. $\rho_{\max}$ is the maximal value of the probability density. $\psi$ is the probability that the random point is not Fisher-separable from $Y$.

**Theorem.** Let $Y \subset B^n$ (the unit ball) with $|Y| < b^n$, and let a probability density on $B^n$ satisfy $\rho_{\max} < C/(r^n V(B^n))$ for constants $C$, $r \in (0, 1]$ independent of $n$. If $2r\alpha > b > 1$, a random point from this density is Fisher-separable from $Y$ with probability $1 - \psi$, where $\psi < C\,(b/(2r\alpha))^n$.

## Sources

- A. N. Gorban, V. A. Makarov, I. Y. Tyukin, "High-dimensional brain in a high-dimensional world: blessing of dimensionality", Entropy 22 (2020), 82, Section 2.3, Theorem 1, <https://doi.org/10.3390/e22010082> (PMC7516518).
