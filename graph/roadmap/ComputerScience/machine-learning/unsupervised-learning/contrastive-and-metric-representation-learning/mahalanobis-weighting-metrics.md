# Mahalanobis weightings of unit spectral norm

For a positive integer $D$, a weighting is a linear map on $\mathbb R^D$ represented by a matrix in

$$
\mathcal M=\{M\in\mathbb R^{D\times D}:\sigma_{\max}(M)=1\},
$$

where $\sigma_{\max}$ denotes the largest singular value. The equality fixes the scale of $M$.
The **squared distance** assigned to $x,x'\in\mathbb R^D$ is

$$
\rho_M(x,x')=\|M(x-x')\|_2^2.
$$

Here $\|\cdot\|_2$ is the Euclidean norm. The matrix of the quadratic form is $M^\top M$. The source calls the linear map $M$ a weighting or a metric; the name asserts no metric axioms for $\rho_M$. A matrix in $\mathcal M$ may be singular, in which case $\rho_M(x,x')=0$ for some $x\ne x'$.

## Depends on

- [Singular values of a linear map](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)
- [Score](../../supervised-learning/pairwise-metric-learning/score.md): the quadratic score with matrix $M^\top M$.

## Proof depends on

None.

## Sources

- N. Verma and K. Branson, [*Sample Complexity of Learning Mahalanobis Distance Metrics*](https://proceedings.neurips.cc/paper_files/paper/2015/file/81c8727c62e800be708dbf37c4695dff-Paper.pdf), Advances in Neural Information Processing Systems 28 (2015), §2, p. 2, including footnote 1.
