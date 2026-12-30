# Weighted volume transmission through a projection chain

Fix integers $1\le r\le d$ and $N\ge2$, positive weights $w_1,\ldots,w_N$, and two $r$-dimensional subspaces of $\mathbb C^d$. Choose $N-1$ intermediate subspaces of the **same rank** $r$. Let $E_j:\mathbb C^r\to\mathbb C^d$ be an orthonormal frame for the $j$th subspace, including the fixed endpoint spaces at $j=0,N$. The weighted score is

$$ S=\prod_{j=1}^N |\det(E_{j-1}^*E_j)|^{w_j}.$$

For link $j$, the raw amplitude $|\det(E_{j-1}^*E_j)|$ is the product of its singular amplitudes; its factor in $S$ is that product to the power $w_j$. Both are independent of the frames chosen for the two spaces. With unit weights, the score is the absolute determinant of the composite transfer $E_0^*P_1\cdots P_{N-1}E_N$, where $P_j=E_jE_j^*$ is the orthogonal projection onto the $j$th subspace. There is no renormalization or claim about the individual singular values of this composite.

Let $\theta_1,\ldots,\theta_r\in[0,\pi/2]$ be the endpoint principal angles, that is, the singular values of $E_0^*E_N$ are $\cos\theta_i$. For $0\le s<N\pi/2$ define $h(s)\ge0$ by

$$ \sum_{j=1}^N\arctan(h(s)/w_j)=s.$$

Then the maximum of $S$ over all choices of the $N-1$ intermediate $r$-dimensional subspaces is attained, and it equals

$$ S_{\max}=\prod_{i=1}^r\prod_{j=1}^N\left(1+\frac{h(\theta_i)^2}{w_j^2}\right)^{-w_j/2}.$$

A chain is a maximizer if and only if there exist orthonormal bases $e_1,\ldots,e_r$ of the initial space and $f_1,\ldots,f_r$ of the terminal space with $\langle e_i,f_k\rangle=\delta_{ik}\cos\theta_i$ for which the following description holds. Put $s_{ji}=\sum_{k=1}^j\arctan(h(\theta_i)/w_k)$, with $s_{0i}=0$. For each $i$ with $\theta_i>0$, set $g_i=(f_i-\cos\theta_i\,e_i)/\sin\theta_i$. For $0\le j\le N$, the $j$th space is spanned by the vectors $\cos(s_{ji})e_i+\sin(s_{ji})g_i$ for the positive angles and $e_i$ for the zero angles. In particular, any choice of endpoint bases satisfying the stated pairing gives a maximizing chain by this construction. If all weights equal $w$, the maximum simplifies to $\prod_i\cos(\theta_i/N)^{Nw}$.

## Depends on

- [Singular values of a linear map](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md): the singular amplitudes of a link and the endpoint principal angles.

## Proof depends on

- [Jacobi's formula](../../../../LinearAlgebra/determinants-and-matrix-identities/derivatives-of-determinants/jacobi-s-formula/jacobi-det-derivative.md): the first variation of $\log S$.
- [Singular value decomposition of a complex matrix](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md): frames with positive link overlaps, and principal bases of the endpoint spaces.

## Expansion

- Existence of the maximum: compactness of the set of orthonormal $r$-frames in $\mathbb C^d$ (a complex Stiefel manifold), on which $S$ is continuous and frame invariant.
- Principal angles and principal vectors of two subspaces of $\mathbb C^d$, defined through the singular value decomposition.
- The derivative of $\log|\det C|$ along a real parameter for an invertible complex matrix $C$: $\operatorname{Re}\operatorname{tr}(C^{-1}\dot C)$.
- Stationary chains of positive score: in suitable frames every link overlap is positive definite and each frame column turns in a plane spanned by an initial principal vector and a direction orthogonal to the initial space.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), (1.29), printed p. 50, for orthogonal projections.

The main result is derived here.
