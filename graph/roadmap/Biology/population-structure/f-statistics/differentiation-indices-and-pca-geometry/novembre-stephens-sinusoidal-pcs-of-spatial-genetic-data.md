# Novembre and Stephens's theorem that principal components of spatially structured genetic data are sinusoidal

When genetic covariance depends only on distance between equally spaced demes on a ring, the covariance matrix is circulant with a Fourier eigenbasis, so principal components can be taken to be sinusoids ordered by Fourier eigenvalues.

Let $n \ge 3$ demes be equally spaced on a circle and let the covariance between demes $j$ and $k$ be $C_{jk} = f(d(j,k))$, where $d(j,k) = \min(|j-k|, n-|j-k|)$ and $f$ is a real function such that $C$ is positive semidefinite. For $0 \le m \le \lfloor n/2\rfloor$ let $\lambda_m = \sum_{d=0}^{n-1} f(\min(d,n-d))\cos(2\pi md/n)$.

**Theorem (Novembre and Stephens, 2008).** $C$ is a symmetric circulant matrix whose eigenvalues are the $\lambda_m$, and it has an orthogonal eigenbasis of Fourier vectors: the constant vector with eigenvalue $\lambda_0$, for even $n$ the vector $((-1)^j)_j$ with eigenvalue $\lambda_{n/2}$, and for $1 \le m \lt n/2$ the pair

$$
u_m(j) = \cos\Bigl(\frac{2\pi mj}{n}\Bigr), \qquad v_m(j) = \sin\Bigl(\frac{2\pi mj}{n}\Bigr), \qquad j = 0,\dots,n-1.
$$

both with eigenvalue $\lambda_m$. If $\lambda_0,\dots,\lambda_{\lfloor n/2\rfloor}$ are distinct, the eigenspaces are exactly the spans of these vectors and the principal components are sinusoids ordered by the size of the $\lambda_m$; if two coincide, as for $C = I$, the principal components within the combined eigenspace are determined only up to rotation and a Fourier basis is one valid choice. Decay of $f$ with distance does not by itself order the $\lambda_m$: for $n = 6$ and $f(0),\dots,f(3) = 1, 0.20, 0.19, 0.01$ the eigenvalues at $m = 0,1,2,3$ are $1.79, 1.00, 0.62, 0.97$. Whenever $\lambda_1 \gt \lambda_m$ for all $m \ge 2$, the leading nonconstant principal components span the frequency-one sinusoids $u_1$, $v_1$. In simulations of habitats on a line and in two dimensions, the source also observes gradient and saddle-shaped components arising from isolation by distance without any migration event.

## Depends on

- [Principal component scores](../../../../Probability/linear-models-multivariate/principal-component-analysis/scores.md)
- [Isolation by distance](../../../coalescent-theory/structured-coalescent/isolation-by-distance.md)

## Proof depends on

- [Fourier eigenvalue of a circulant matrix](../../../../LinearAlgebra/special-matrices/circulant-matrices/eigenvalues-of-circulant-matrices/circulant-eigenvalue.md)
- [Circulant matrices are diagonalized by the Fourier matrix](../../../../LinearAlgebra/special-matrices/circulant-matrices/eigenvalues-of-circulant-matrices/circulant-mul-fourier-matrix.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Circulant matrices and their diagonalisation by the discrete Fourier basis.
2. Real eigenvectors of a symmetric circulant matrix as cosine and sine pairs, and the eigenvalue formula.
3. Ordering of principal components by the eigenvalues, the counterexample to automatic ordering, and the sufficient condition for frequency-one leading components.

## Sources

- [Novembre and Stephens, *Interpreting principal component analyses of spatial population genetic variation*, Nature Genetics (2008)](https://doi.org/10.1038/ng.139)
