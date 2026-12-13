# Maximum likelihood parameters of Gaussian discriminant analysis

Let $(y_k, x_k)_{k < m}$ be
labelled data, with labels in a finite nonempty set of classes and features
$x_k \in \mathbb{R}^\iota$ for a finite index set $\iota$. For a given matrix $S$, the estimate
takes as prior the class frequencies (the uniform distribution when there are no examples), as means
the [class sample means](mle-mean.md), and $S$ unchanged as the precision matrix.

For its optimality, see [Maximum likelihood estimation](likelihood-le-mle.md).
