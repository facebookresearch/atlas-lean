# Weighted volume transmission through a projection chain

Fix integers $1\le r\le d$ and $N\ge2$, positive weights $w_1,\ldots,w_N$, and two $r$-dimensional subspaces of $\mathbb C^d$. Choose $N-1$ intermediate subspaces of the **same rank** $r$. Let $E_j:\mathbb C^r\to\mathbb C^d$ be an orthonormal frame for the $j$th subspace, including the fixed endpoint spaces at $j=0,N$. The weighted score is

$$ S=\prod_{j=1}^N |\det(E_{j-1}^*E_j)|^{w_j}.$$

For link $j$, the raw amplitude $|\det(E_{j-1}^*E_j)|$ is the product of its singular amplitudes; its factor in $S$ is that product to the power $w_j$. Both are independent of the frames chosen for the two spaces. With unit weights this is the absolute determinant of the composite transfer in endpoint frames, with no renormalization; it is not a statement about each singular value of the composite.

Let $\theta_1,\ldots,\theta_r\in[0,\pi/2]$ be the endpoint principal angles, that is, the singular values of $E_0^*E_N$ are $\cos\theta_i$. For $0\le s<N\pi/2$ define $h(s)\ge0$ by

$$ \sum_{j=1}^N\arctan(h(s)/w_j)=s.$$

Then the maximum of $S$ over all choices of the $N-1$ intermediate $r$-dimensional subspaces is attained, and it equals

$$ S_{\max}=\prod_{i=1}^r\prod_{j=1}^N\left(1+\frac{h(\theta_i)^2}{w_j^2}\right)^{-w_j/2}.$$

Every maximizer rotates in endpoint principal planes. In plane $i$ it advances by $\arctan(h(\theta_i)/w_j)$ on link $j$, without wrapping. If all weights equal $w$, the maximum simplifies to $\prod_i\cos(\theta_i/N)^{Nw}$.

## Depends on

- [Singular values of a linear map](../../../LinearAlgebra/matrix-decompositions/singular-values/singular-values.md): the singular amplitudes of a link and the endpoint principal angles.

## Proof depends on

- [Jacobi's formula](../../../LinearAlgebra/determinants-and-matrix-identities/jacobi-s-formula/jacobi-det-derivative.md): the first variation of $\log S$.
- [Singular value decomposition of a complex matrix](../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md): frames with positive link overlaps, and principal bases of the endpoint spaces.

## Expansion

- Existence of the maximum: compactness of the set of orthonormal $r$-frames in $\mathbb C^d$ (a complex Stiefel manifold), on which $S$ is continuous and frame invariant.
- Principal angles and principal vectors of two subspaces of $\mathbb C^d$, defined through the singular value decomposition.
- The derivative of $\log|\det C|$ along a real parameter for an invertible complex matrix $C$: $\operatorname{Re}\operatorname{tr}(C^{-1}\dot C)$.
- Stationary chains of positive score: in suitable frames every link overlap is positive definite and each frame column turns in a plane spanned by an initial principal vector and a direction orthogonal to the initial space.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), (1.29), printed p. 50, and (2.5), printed p. 64, for orthogonal projections and vector expectation conventions.

The main result is derived here.
