# Linsker infomax principle for Gaussian linear networks

For a linear neuron with Gaussian input, additive Gaussian output noise and a fixed weight norm, the transmitted information is maximized exactly when the weight vector is a leading principal eigenvector of the input covariance: Linsker's infomax principle reproduces principal component analysis.

Let $x \sim N(0, C)$ in $\mathbb{R}^n$ with $C$ symmetric positive definite and eigenvalues $\lambda_1 > \lambda_2 \ge \dots \ge \lambda_n > 0$, let $y = w^\top x + \nu$ with independent noise $\nu \sim N(0, \sigma^2)$, $\sigma > 0$, and constrain $\|w\| = 1$. By the [log-determinant formula for Gaussian linear channels](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md), $I(x; y) = \frac{1}{2}\log\big(1 + w^\top C w / \sigma^2\big)$.

**Theorem (Linsker, 1988).** Under the hypotheses above, the maximizers of $I(x; y)$ over the unit sphere are exactly $w = \pm e_1$, the unit eigenvectors of $\lambda_1$, and

$$
\max_{\|w\| = 1} I(x; y) = \frac{1}{2} \log\Big(1 + \frac{\lambda_1}{\sigma^2}\Big) .
$$

For $m$ outputs $y = W x + \nu$ with orthonormal rows $W W^\top = I_m$ and $\lambda_m > \lambda_{m+1}$, the Cauchy interlacing inequalities for $W C W^\top$ show in the same way that the maximizers are exactly the $W$ whose row space is the span of the top $m$ eigenvectors. Linsker relates this principle to Hebbian learning with weight normalization.

## Depends on

- [Mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)

## Proof depends on

- [Mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)
- [Hotelling's characterization of the principal axes](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Cauchy interlacing, upper half](../../../../Analysis/operator-theory/eigenvalue-inequalities/cauchy-interlacing-theorem/eigenvalue-compression-le-eigenvalue.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Gaussian channel formula for the information of a linear neuron, via the log-determinant page.
2. Monotonicity of the logarithm and the Rayleigh-quotient maximization over the unit sphere.
3. Multi-output extension by Cauchy interlacing and the link with normalized Hebbian learning.

## Sources

- [R. Linsker, *Self-organization in a perceptual network*, Computer 21(3) (1988), 105-117](https://doi.org/10.1109/2.36)
