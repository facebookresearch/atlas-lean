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

- [Principal angles of two subspaces of the same dimension](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/principal-angles-of-two-subspaces.md), for the link factors and the endpoint bases
- [Triangle inequality for the vectors of principal angles](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/triangle-inequality-for-principal-angles.md), for the upper bound
- [The best weighted split of one angle](weighted-split-of-one-angle.md), for the upper bound and the value
- [Weak majorization and nondecreasing convex functions](../../../inequalities/majorization-bounds-for-sums-of-convex-functions/weak-majorization-and-nondecreasing-convex-functions.md), for the upper bound
- [Stationary projection chains lie in principal planes](stationary-projection-chains-lie-in-principal-planes.md), for the form of the maximizers

## Expansion

The steps of the proof have pages, listed above: the upper bound comes from the triangle inequality for principal angles, the best split of one angle and weak majorization; the described chains attain it; and every maximizer is a stationary chain, which has the described form. It remains to compare the result with the literature on geodesics of Grassmann manifolds and on products of cosines of principal angles.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), (1.29), printed p. 50, for orthogonal projections.

The main result is derived here.
