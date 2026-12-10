# Fisher separability of a point from a finite set

This page defines when a point of $\mathbb{R}^n$ can be cut off from a finite set by the simple linear functional of Fisher's discriminant with a given threshold. It also says how this condition reads geometrically, as a condition that the point avoids certain balls.

**Definition.** Let $(\cdot, \cdot)$ be the standard inner product on $\mathbb{R}^n$, with norm $\|z\| = \sqrt{(z, z)}$, and let $0 < \alpha < 1$. A point $x$ is **Fisher-separable** from a finite set $Y$ with threshold $\alpha$ if

$$(x, y) \le \alpha\, (x, x) \quad \text{for all } y \in Y ,$$

i.e. the linear functional $z \mapsto (x, z)$ with threshold $\alpha(x,x)$ separates $x$ from $Y$; for whitened data (mean zero, identity covariance) this is Fisher's linear discriminant. Equivalently, $x$ is not separable from $y$ iff $x$ lies in the ball $\| z - y/(2\alpha) \| < \|y\|/(2\alpha)$ of points $z \in \mathbb{R}^n$.

## Sources

- A. N. Gorban, V. A. Makarov, I. Y. Tyukin, "High-dimensional brain in a high-dimensional world: blessing of dimensionality", Entropy 22 (2020), 82, Section 2, Definition 1 and Eq. (2), <https://doi.org/10.3390/e22010082> (PMC7516518).
