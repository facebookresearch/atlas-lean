# Asymptotic exactness of the Fisher sphere bound

This page asks how sharp, for large dimension $n$, the explicit estimate is for the probability that a random point on the unit sphere of $\mathbb{R}^n$ fails to be Fisher-separable from a fixed point of the sphere. The random point comes from a rotationally invariant distribution.

**Setting.** Let $(\cdot, \cdot)$ be the standard inner product on $\mathbb{R}^n$ and $0 < \alpha < 1$. A point $x$ is Fisher-separable from $y$ with threshold $\alpha$ if $(x, y) \le \alpha\, (x, x)$. $S^{n-1}$ is the unit sphere of $\mathbb{R}^n$. $p_y(\alpha)$ is the probability that $x$ is not Fisher-separable from $y$ with threshold $\alpha$. A bound is asymptotically exact when the ratio of $p_y(\alpha)$ to the right-hand side of the bound tends to $1$ as $n \to \infty$.

**Theorem.** Let $y \in S^{n-1}$, and let $x$ be drawn from a rotationally invariant distribution on $S^{n-1}$. For the bound

$$p_y(\alpha) < \frac{(1 - \alpha^2)^{(n-1)/2}}{\alpha \sqrt{2\pi (n-1)}},$$

and this bound is asymptotically exact as $n \to \infty$: the ratio of $p_y(\alpha)$ to $\frac{(1 - \alpha^2)^{(n-1)/2}}{\alpha \sqrt{2\pi (n-1)}}$ tends to $1$.

## Expansion

Comparing the empirical distribution of $p_y(\alpha)$ with this formula defines an effective data dimension that is robust to noise and non-i.i.d. structure.

## Sources

- A. N. Gorban, V. A. Makarov, I. Y. Tyukin, "High-dimensional brain in a high-dimensional world: blessing of dimensionality", Entropy 22 (2020), 82, Section 4, Eq. (7), <https://doi.org/10.3390/e22010082> (PMC7516518).
