# Sample size for Fisher separability on a sphere

This page asks how large an i.i.d. sample from a rotationally invariant distribution on the unit sphere of $\mathbb{R}^n$ may be, for a prescribed probability. It considers two cases: all sample points stay Fisher-separable from a given point, or the whole sample stays Fisher-separable.

**Setting.** Let $(\cdot, \cdot)$ be the standard inner product on $\mathbb{R}^n$ and $0 < \alpha < 1$. A point $x$ is Fisher-separable from a finite set $Y$ with threshold $\alpha$ if $(x, y) \le \alpha\, (x, x)$ for all $y \in Y$. A finite set is Fisher-separable with threshold $\alpha$ if every point is Fisher-separable from the rest. $S^{n-1}$ is the unit sphere of $\mathbb{R}^n$, and $|Y|$ is the number of points of $Y$. The term w.p. means with probability.

**Theorem.** Let $n \ge 4$ and $y \in S^{n-1}$, and consider a rotationally invariant distribution on $S^{n-1}$; if $Y$ is an i.i.d. sample from such a distribution and $0 < \psi < 1$, then

$$|Y| \frac{(1 - \alpha^2)^{(n-1)/2}}{\alpha\sqrt{2\pi(n-1)}} < \psi \ \Rightarrow\ \text{all sample points are separable from a given } y \text{ w.p.} > 1 - \psi, \qquad |Y|^2 \frac{(1 - \alpha^2)^{(n-1)/2}}{\alpha\sqrt{2\pi(n-1)}} < \psi \ \Rightarrow\ Y \text{ is Fisher-separable w.p.} > 1 - \psi .$$

## Expansion

The sample-size criteria follow from the union bound over $|Y|$ (or $|Y|^2$ ordered pairs) events. With $\alpha = 0.8$ and $\psi = 0.01$, the guaranteed separable sample size grows very rapidly with $n$, so dimensions of $30$ to $50$ already count as high.

## Sources

- A. N. Gorban, V. A. Makarov, I. Y. Tyukin, "High-dimensional brain in a high-dimensional world: blessing of dimensionality", Entropy 22 (2020), 82, Section 4, Eqs. (13)–(14) and Table 1, <https://doi.org/10.3390/e22010082> (PMC7516518).
