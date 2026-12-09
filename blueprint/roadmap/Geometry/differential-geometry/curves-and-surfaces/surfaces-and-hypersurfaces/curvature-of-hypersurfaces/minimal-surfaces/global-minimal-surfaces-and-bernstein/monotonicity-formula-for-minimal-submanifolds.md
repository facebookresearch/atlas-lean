# Monotonicity formula for minimal submanifolds in Euclidean space

For a minimal surface $\Sigma \subset \mathbb{R}^n$ ($n \ge 3$) and any center $x_0 \in \mathbb{R}^n$ disjoint from $\partial\Sigma$, the normalized area ratio $r^{-2}\mathrm{Area}(\Sigma \cap B_r(x_0))$ is nondecreasing in $r$ up to the distance from $x_0$ to $\partial\Sigma$, and is constant if and only if $\Sigma$ is a cone centered at $x_0$.

Let $\Sigma \subset \mathbb{R}^n$ ($n \ge 3$) be a properly immersed smooth minimal surface, let $x_0 \in \mathbb{R}^n$, and let $R > 0$ satisfy $B_R(x_0) \cap \partial\Sigma = \varnothing$. For every $0 < s < r < R$,

$$\frac{\mathrm{Area}(\Sigma \cap B_r(x_0))}{r^2} - \frac{\mathrm{Area}(\Sigma \cap B_s(x_0))}{s^2} = \int_{\Sigma \cap (B_r(x_0) \setminus B_s(x_0))} \frac{\|(x - x_0)^\perp\|^2}{\|x - x_0\|^{4}}\,dA(x) \ge 0,$$

where $(x - x_0)^\perp$ denotes the orthogonal projection of $x - x_0$ onto the normal space $T_x^\perp \Sigma$. In particular, if $x_0 \in \Sigma$ is a smooth point of multiplicity $1$, then $\mathrm{Area}(\Sigma \cap B_r(x_0)) \ge \pi r^2$ for all $0 < r < R$. The analogous identity holds for $k$-dimensional minimal submanifolds with exponent $k + 2$ and ratio $r^{-k}\mathcal{H}^k(\Sigma \cap B_r(x_0))$.

## Depends on

- [Area variation with the boundary held fixed](../area-variation.md)
- [Riemannian volume](../../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Area variation with the boundary held fixed](../area-variation.md)
- [Riemannian volume](../../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Sources

- T. H. Colding and W. P. Minicozzi II, [*A Course in Minimal Surfaces*](https://doi.org/10.1090/gsm/121), AMS GSM 121, 2011, Ch. 1, §1, Theorem 1.16 and Equation (1.13), pp. 11–13.
- L. Simon, *Lectures on Geometric Measure Theory*, Proc. CMA ANU Vol. 3, 1983, Ch. 4, §17, Theorem 17.6, pp. 84–88.
