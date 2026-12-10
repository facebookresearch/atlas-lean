# Fisher non-separability bound on the sphere

This page gives an explicit estimate, for each dimension $n$ and threshold, of the probability that a random point on the unit sphere of $\mathbb{R}^n$ fails to be Fisher-separable from a fixed point of the sphere. The random point comes from a rotationally invariant distribution.

**Setting.** Let $(\cdot, \cdot)$ be the standard inner product on $\mathbb{R}^n$ and $0 < \alpha < 1$. A point $x$ is Fisher-separable from $y$ with threshold $\alpha$ if $(x, y) \le \alpha\, (x, x)$. $S^{n-1}$ is the unit sphere of $\mathbb{R}^n$. $p_y(\alpha)$ is the probability that $x$ is not Fisher-separable from $y$ with threshold $\alpha$.

**Theorem.** Let $y \in S^{n-1}$, $n \ge 4$, and let $x$ be drawn from a rotationally invariant distribution on $S^{n-1}$. The probability that $x$ is not Fisher-separable from $y$ satisfies

$$p_y(\alpha) < \frac{(1 - \alpha^2)^{(n-1)/2}}{\alpha \sqrt{2\pi (n-1)}}.$$

## Expansion

On the sphere, $(x, x) = 1$, so the non-separable points form the cap $\{x : (x, y) > \alpha\}$, whose base has radius $\sqrt{1 - \alpha^2}$. Its area is less than the lateral area of the tangent cone over the same base, whose slant length is $\sqrt{1-\alpha^2}/\alpha$, giving

$$p_y(\alpha) < \frac{A_{n-2}}{A_{n-1}} \cdot \frac{(1-\alpha^2)^{(n-1)/2}}{\alpha (n-1)}, \qquad A_{m} = \frac{2\pi^{(m+1)/2}}{\Gamma\big(\tfrac{m+1}{2}\big)} .$$

Then $A_{n-2}/A_{n-1} = \Gamma(n/2)/\big(\sqrt\pi\, \Gamma((n-1)/2)\big)$, and log-convexity of $\Gamma$ with $\Gamma(x+1) = x\Gamma(x)$ gives $\Gamma(n/2)/\Gamma((n-1)/2) < \sqrt{(n-1)/2}$ for $n \ge 4$, which yields the bound.

## Sources

- A. N. Gorban, V. A. Makarov, I. Y. Tyukin, "High-dimensional brain in a high-dimensional world: blessing of dimensionality", Entropy 22 (2020), 82, Section 4, Eq. (11), <https://doi.org/10.3390/e22010082> (PMC7516518).
