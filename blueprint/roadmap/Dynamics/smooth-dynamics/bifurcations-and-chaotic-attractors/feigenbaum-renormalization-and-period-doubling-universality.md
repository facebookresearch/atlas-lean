# Feigenbaum renormalization and period-doubling universality

The period-doubling renormalization operator $\mathcal{R}f(x) = -\alpha\, f(f(-x / \alpha))$ on even analytic unimodal maps with a quadratic critical point has a hyperbolic fixed point $g$ with a single unstable eigenvalue $\delta \approx 4.6692016$. Generic one-parameter unimodal families therefore share universal cascade scaling constants.

## Statement

Consider even analytic unimodal maps $f : [-1, 1] \to [-1, 1]$ normalized by $f(0) = 1$ and $f''(0) < 0$, and define the **period-doubling renormalization operator**

$$
(\mathcal{R}f)(x) = -\alpha(f)\, f\!\left(f\!\left(-\frac{x}{\alpha(f)}\right)\right), \qquad \alpha(f) = -\frac{1}{f(1)} > 0,
$$

on the domain of maps for which $f(1) < 0$, $f(f(1)) > -f(1)$, and $f$ maps $[-|f(1)|, |f(1)|]$ so that $\mathcal{R}f$ is again unimodal on $[-1, 1]$. Then:

1. (**Existence of the Feigenbaum–Cvitanović fixed point.**) There exists an even analytic function $g$ on a complex neighborhood of $[-1, 1]$ satisfying $\mathcal{R}g = g$ with $g(0) = 1$, $g''(0) < 0$, and scaling constant $\alpha = -1/g(1) = 2.502907875\dots$.
2. (**Hyperbolicity with codimension-one stable manifold.**) On an appropriate Banach space of even analytic functions on a complex domain containing $[-1, 1]$, the Fréchet derivative $D\mathcal{R}(g)$ is compact and has a simple real eigenvalue $\delta = 4.669201609\dots > 1$, while the remainder of its spectrum lies strictly inside the open unit disk $\{z \in \mathbb{C} : |z| < 1\}$.
3. (**Parameter universality.**) If a smooth one-parameter family $\{f_\mu\}$ crosses the codimension-one local stable manifold $W^s(g)$ transversely at $\mu = \mu_\infty$, then the parameter values $\mu_n$ of the $n$-th period-doubling bifurcation satisfy

    $$
    \lim_{n \to \infty} \frac{\mu_n - \mu_{n-1}}{\mu_{n+1} - \mu_n} = \delta, \qquad \lim_{n \to \infty} \frac{\mu_\infty - \mu_n}{\mu_\infty - \mu_{n+1}} = \delta.
    $$

## Expansion

This frontier umbrella result splits into the following modular analytic and dynamical components:

- **Banach space and domain of $\mathcal{R}$:** define the Epstein / quadratic-like germ space of even analytic maps on a complex disk $D$ containing $[-1, 1]$ and prove compactness of $D\mathcal{R}$.
- **Fixed-point existence and uniqueness:** either Lanford's computer-assisted contraction proof in a ball around an explicit polynomial approximation, or Sullivan's complex bounds and Lyubich's quadratic-like renormalization rigidity establishing global uniqueness and hyperbolicity.
- **Spectral gap of $D\mathcal{R}(g)$:** isolate the unique unstable real eigenvalue $\delta > 1$ and bound the spectral radius on the codimension-one stable subspace strictly below $1$.
- **Transverse family universality:** deduce the asymptotic ratio $\lim (\mu_n - \mu_{n-1})/(\mu_{n+1} - \mu_n) = \delta$ from the local stable/unstable manifold theorem on the Banach space and the characterization of period-doubling bifurcation hypersurfaces $\Sigma_n = \mathcal{R}^{-n}(\Sigma_0)$.

## Depends on

- [Period-doubling (flip) bifurcation for scalar maps](period-doubling-flip-bifurcation.md)

## Proof depends on

- [Period-doubling (flip) bifurcation for scalar maps](period-doubling-flip-bifurcation.md)
- [Local stable and unstable sets at a hyperbolic fixed point](../stable-manifold-theorem/stable-unstable-manifolds-exist.md)

## Sources

- O. E. Lanford III, ["A computer-assisted proof of the Feigenbaum conjectures"](https://doi.org/10.1090/S0273-0979-1982-15008-X), *Bulletin of the American Mathematical Society* 6 (1982), no. 3, 427–434, for items 1 and 2 (computer-assisted).
- J.-P. Eckmann and P. Wittwer, ["A complete proof of the Feigenbaum conjectures"](https://doi.org/10.1007/BF01013368), *Journal of Statistical Physics* 46 (1987), 455–475, for items 1 and 2.
- M. Lyubich, ["Feigenbaum–Coullet–Tresser universality and Milnor's hairiness conjecture"](https://doi.org/10.2307/120968), *Annals of Mathematics* 149 (1999), no. 2, 319–420, §1.2, Hyperbolicity Theorem (item 2) and Universality Theorem (item 3); numbering as in arXiv:math/9903201.
- W. de Melo and S. van Strien, [*One-Dimensional Dynamics*](https://doi.org/10.1007/978-3-642-78043-1), Springer, 1993, Chapter VI (renormalization and Feigenbaum universality).
