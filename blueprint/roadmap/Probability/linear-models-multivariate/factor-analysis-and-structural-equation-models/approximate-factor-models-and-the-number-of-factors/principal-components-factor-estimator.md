# Principal-components estimator of the factors

In the [approximate factor model](approximate-factor-model.md), fix a number of factors $k < \min\{N, T\}$. The *principal-components estimator* $\tilde F^k$ is $\sqrt{T}$ times the eigenvectors of the $k$ largest eigenvalues of the $T \times T$ matrix $X X'$, so that $\tilde F^{k\prime}\tilde F^k / T = I_k$, with loadings $\tilde\Lambda^{k\prime} = \tilde F^{k\prime} X / T$. Equivalently from the $N \times N$ matrix $X'X$: with $\bar\Lambda^k$ equal to $\sqrt{N}$ times the eigenvectors of its $k$ largest eigenvalues and $\bar F^k = X \bar\Lambda^k / N$, the rescaled estimator is

$$
\hat F^k = \bar F^k (\bar F^{k\prime} \bar F^k / T)^{1/2}.
$$

The average squared residual with $k$ estimated factors is

$$
V(k, \hat F^k) = \min_{\Lambda} \frac{1}{NT} \sum_{i=1}^{N} \sum_{t=1}^{T} \bigl(X_{it} - \lambda_i^{k\prime} \hat F_t^k\bigr)^2,
$$

and it is the same for $\tilde F^k$, $\bar F^k$ and $\hat F^k$, which span the same column space.

## Depends on

- [Approximate factor model](approximate-factor-model.md)
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- J. Bai and S. Ng, "Determining the number of factors in approximate factor models", *Econometrica* 70(1):191–221, 2002, <https://doi.org/10.1111/1468-0262.00273>: Section 3 and equation (7) in Section 4.
