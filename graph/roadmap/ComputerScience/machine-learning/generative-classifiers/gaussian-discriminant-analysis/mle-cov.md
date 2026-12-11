# Pooled covariance estimate

Let $(y_k, x_k)_{k < m}$ be labelled data, with labels in a
finite set of classes and features $x_k \in \mathbb{R}^\iota$ for a finite index set $\iota$. The
pooled covariance estimate is $m^{-1}$ times the sum of the residual outer products
$(x_k - \bar{x}_{y_k})(x_k - \bar{x}_{y_k})^{\mathsf{T}}$ about the [class sample
means](mle-mean.md) $\bar{x}_c$, and the zero matrix when $m = 0$.

For its optimality, see [Maximum likelihood estimation of Gaussian discriminant
analysis](likelihood-le-mle-mle-cov.md).
