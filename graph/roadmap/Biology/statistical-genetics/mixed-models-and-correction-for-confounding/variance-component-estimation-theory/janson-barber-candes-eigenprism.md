# EigenPrism inference for high-dimensional signal-to-noise ratios

Without sparsity and with at least as many variables as observations, a weighted sum of squared eigen-coordinates of the response, with weights summing to zero, is conditionally unbiased for the squared signal norm and has an explicit exact conditional variance.

Let $y=X\beta+\varepsilon$ with $X$ an $n\times p$ matrix ($p\ge n$) of independent $N(0,1)$ entries, $\varepsilon\sim N(0,\sigma^2I_n)$ independent of $X$, $\beta$ fixed with $\tau^2=\|\beta\|^2$, let $XX^\top/p=U\Lambda U^\top$ with eigenvalues $\lambda_1,\dots,\lambda_n$, $z=U^\top y$, and let weights $w\in\mathbb{R}^n$ depend only on $\Lambda$ with $\sum_iw_i=0$ and $\sum_iw_i\lambda_i=1$; put $a_i=w_i\lambda_i$.

**Theorem (Janson, Barber and Candès, 2017).** Under the hypotheses above $T=\sum_iw_iz_i^2$ satisfies

$$
\mathbb{E}[T\mid\Lambda]=\tau^2,\qquad \operatorname{Var}(T\mid\Lambda)=\frac{2\tau^4\bigl(p\sum_ia_i^2-1\bigr)}{p+2}+4\tau^2\sigma^2\sum_iw_i^2\lambda_i+2\sigma^4\sum_iw_i^2.
$$

This holds because the right singular vectors of $X$ are Haar distributed independently of $(U,\Lambda)$, so $z_i=\sqrt{p\lambda_i}\,\tau u_i+\varepsilon'_i$ with $u$ the first $n$ coordinates of a uniform point on the unit sphere of $\mathbb{R}^p$ and $\varepsilon'\sim N(0,\sigma^2I_n)$ independent; the sphere moments $\mathbb{E}u_i^2=1/p$, $\mathbb{E}u_i^4=3/(p(p+2))$ and $\mathbb{E}u_i^2u_j^2=1/(p(p+2))$ give the variance. EigenPrism chooses the weights by a convex program built on these moments; that program and its coverage guarantee are not restated here.

## Depends on

None.

## Proof depends on

- [Expected quadratic form of an error vector with scalar second moments](../../../../Probability/linear-models-multivariate/ordinary-least-squares/unbiasedness-of-rss-n-k-in-the-gaussian-free-cla/integral-dot-product.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Haar invariance of the right singular vectors of a Gaussian design and the representation of the eigen-coordinates.
2. Second and fourth moments of coordinates of a uniform point on the sphere.
3. Conditional mean and exact conditional variance of the weighted statistic.

## Sources

- [L. Janson, R. F. Barber and E. Candes, *EigenPrism: inference for high dimensional signal-to-noise ratios*, Journal of the Royal Statistical Society Series B 79 (2017), 1037-1065](https://doi.org/10.1111/rssb.12203)
