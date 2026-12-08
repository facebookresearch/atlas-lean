# Fisher separability of a random set in a ball

This page asks how likely it is that a whole finite set of random points in the $n$-dimensional unit ball is Fisher-separable, so that each point is cut off from all the others by a linear functional. Each point is drawn independently from a density that is not too concentrated, and the number of points may grow exponentially with $n$.

**Setting.** Let $(\cdot, \cdot)$ be the standard inner product on $\mathbb{R}^n$ and $0 < \alpha < 1$. A point $x$ is Fisher-separable from a finite set $Y$ with threshold $\alpha$ if $(x, y) \le \alpha\, (x, x)$ for all $y \in Y$. A finite set is Fisher-separable with threshold $\alpha$ if every point is Fisher-separable from the rest. Here $B^n$ is the unit ball of $\mathbb{R}^n$ and $V(B^n)$ is its volume. $|Y|$ is the number of points of $Y$, and $b$ is a constant. $\rho_{\max}$ is the maximal value of a probability density. $\psi$ is the probability that $Y$ is not Fisher-separable.

**Theorem.** Consider probability densities on $B^n$ (the unit ball) that satisfy $\rho_{\max} < C/(r^n V(B^n))$ for constants $C$, $r \in (0, 1]$ independent of $n$, and let $|Y| < b^n$. If the points of $Y$ themselves are drawn independently from such densities and $2r\alpha > b^2 > 1$, then $Y$ is Fisher-separable with probability $1 - \psi$, $\psi < C\,(b^2/(2r\alpha))^n$.

So exponentially large random sets are separable by simple linear functionals with probability tending to one.

## Expansion

For example, an i.i.d. uniform sample of $2.7 \times 10^6$ points in the $100$-dimensional ball is Fisher-separable with probability above $0.99$.

## Sources

- A. N. Gorban, V. A. Makarov, I. Y. Tyukin, "High-dimensional brain in a high-dimensional world: blessing of dimensionality", Entropy 22 (2020), 82, Section 2.3, Theorem 2, <https://doi.org/10.3390/e22010082> (PMC7516518).
