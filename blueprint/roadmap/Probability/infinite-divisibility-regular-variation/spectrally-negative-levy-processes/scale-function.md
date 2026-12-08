# Scale functions of a spectrally negative Lévy process

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Laplace exponent $\psi$ and right inverse $\Phi$, and let $q \ge 0$. A $q$-scale function of $X$ is a function $W^{(q)} : \mathbb R \to [0, \infty)$ with $W^{(q)}(x) = 0$ for $x < 0$, right-continuous on $[0, \infty)$, whose [Laplace transform](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md) satisfies

$$\int_0^\infty e^{-\beta x}\, W^{(q)}(x)\, dx = \frac{1}{\psi(\beta) - q} \qquad \text{for every } \beta > \Phi(q).$$

Its existence and uniqueness are the separate node [Existence and uniqueness of scale functions](existence-and-uniqueness-of-scale-functions.md) of this folder; $W = W^{(0)}$ is the scale function, and $Z^{(q)}(x) = 1 + q\int_0^x W^{(q)}(y)\, dy$.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $\psi$ and $\Phi$.
- [The one-sided Laplace transform](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md): the defining transform.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Definition 1.1 and equation (2.27).
