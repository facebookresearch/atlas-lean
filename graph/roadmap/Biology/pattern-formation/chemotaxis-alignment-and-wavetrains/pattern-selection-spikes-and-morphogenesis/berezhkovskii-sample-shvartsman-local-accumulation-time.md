# Berezhkovskii-Sample-Shvartsman local accumulation time theorem for morphogen gradient formation

For a morphogen made by a localized source, diffusing and degraded linearly, the local accumulation time of the steady gradient is $(1 + x/\lambda)/(2k)$, so the gradient forms progressively with speed $2\sqrt{Dk}$.

Let $D, k, j > 0$, $\lambda = \sqrt{D/k}$, and let $c(x, t)$ solve $c_t = Dc_{xx} - kc$ for $x > 0$, $t > 0$, with $c(x, 0) = 0$ and source flux $-Dc_x(0, t) = j$. Its steady state is $c_s(x) = (j\lambda/D)e^{-x/\lambda}$, and the local accumulation time is $\tau(x) = \int_0^\infty \left( 1 - c(x, t)/c_s(x) \right) dt$.

**Theorem (Berezhkovskii–Sample–Shvartsman 2011).** Under the hypotheses above, for every $x \ge 0$,

$$
\tau(x) = \frac{1}{2k}\left( 1 + \frac{x}{\lambda} \right) = \frac{1}{2k} + \frac{x}{2\sqrt{Dk}} .
$$

The proof uses the Laplace transform: $\tau(x) = -\frac{d}{ds}\left[ s\hat c(x, s)/c_s(x) \right]_{s=0}$ with $s\hat c(x, s)/c_s(x) = \sqrt{k/(k+s)}\,\exp\!\left( -x\left( \sqrt{(k+s)/D} - \sqrt{k/D} \right) \right)$.

## Depends on

None.

## Proof depends on

- [Exponential profile is a bounded steady state](../../../../Biology/pattern-formation/morphogen-gradients-and-the-french-flag-model/is-steady-state-profile.md)
- [Laplace transform of a causal convolution](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-causal-convolution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Synthesis–diffusion–degradation model with a boundary flux source and its steady gradient
2. Laplace-transform representation of the local accumulation time
3. Explicit evaluation and the linear growth in distance from the source

## Sources

- [A. M. Berezhkovskii, C. Sample and S. Y. Shvartsman, *Formation of morphogen gradients: Local accumulation time*, Phys. Rev. E 83 (2011), 051906](https://doi.org/10.1103/PhysRevE.83.051906)
