# Feigenbaum's renormalization fixed point and its hyperbolicity

The period-doubling renormalization operator $\mathcal{R}f(x) = -\alpha\, f(f(-x / \alpha))$ on even analytic unimodal maps with a quadratic critical point has a hyperbolic fixed point $g$ with a one-dimensional unstable manifold and a codimension-one stable manifold.

## Statement

Consider even analytic unimodal maps $f : [-1, 1] \to [-1, 1]$ normalized by $f(0) = 1$ and $f''(0) < 0$, and define the **period-doubling renormalization operator**

$$
(\mathcal{R}f)(x) = -\alpha(f)\, f\!\left(f\!\left(-\frac{x}{\alpha(f)}\right)\right), \qquad \alpha(f) = -\frac{1}{f(1)} > 0,
$$

on the domain of maps for which $f(1) < 0$, $f(f(1)) > -f(1)$, and $f$ maps $[-|f(1)|, |f(1)|]$ so that $\mathcal{R}f$ is again unimodal on $[-1, 1]$. Then $\mathcal{R}$ has a fixed point $g$, an even analytic function on a complex neighborhood of $[-1, 1]$ with $g(0) = 1$ and $g''(0) < 0$, and on an appropriate Banach space of analytic maps $g$ is a hyperbolic fixed point of $\mathcal{R}$ whose unstable manifold is one-dimensional and whose stable manifold has codimension one.

## Expansion

This frontier umbrella result splits into the following modular analytic and dynamical components:

- **Banach space and domain of $\mathcal{R}$:** define the Epstein / quadratic-like germ space of even analytic maps on a complex disk $D$ containing $[-1, 1]$ and prove compactness of $D\mathcal{R}$.
- **Fixed-point existence and uniqueness:** either Lanford's computer-assisted contraction proof in a ball around an explicit polynomial approximation, or Sullivan's complex bounds and Lyubich's quadratic-like renormalization rigidity establishing global uniqueness and hyperbolicity.
- **Spectral gap of $D\mathcal{R}(g)$:** isolate the unique unstable real eigenvalue $\delta > 1$ and bound the spectral radius on the codimension-one stable subspace strictly below $1$.

## Depends on

- [Period-doubling (flip) bifurcation for scalar maps](period-doubling-flip-bifurcation.md)

## Proof depends on

- [Period-doubling (flip) bifurcation for scalar maps](period-doubling-flip-bifurcation.md)
- [Local stable and unstable sets at a hyperbolic fixed point](../stable-manifold-theorem/stable-unstable-manifolds-exist.md)

## Sources

- M. Lyubich, ["Feigenbaum–Coullet–Tresser universality and Milnor's hairiness conjecture"](https://doi.org/10.2307/120968), *Annals of Mathematics* 149 (1999), no. 2, 319–420, §1.2, Hyperbolicity Theorem, in the numbering of arXiv:math/9903201v1.
- W. de Melo and S. van Strien, [*One-Dimensional Dynamics*](https://doi.org/10.1007/978-3-642-78043-1), Springer, 1993, Chapter VI (renormalization and Feigenbaum universality).
