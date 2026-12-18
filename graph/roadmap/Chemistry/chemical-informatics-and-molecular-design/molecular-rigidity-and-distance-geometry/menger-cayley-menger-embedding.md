# Menger Cayley-Menger Criterion for Euclidean Embeddability

A finite semimetric space embeds isometrically in $\mathbb{R}^d$ exactly when a nested chain of its points has Cayley-Menger determinants of simplex sign up to some dimension $r\le d$ and every one- or two-point extension of the top simplex has vanishing determinant.

Let $P=\{p_0,\dots,p_n\}$ carry a semimetric $\delta$: $\delta_{ij}=\delta_{ji}\ge 0$, with $\delta_{ij}=0$ if and only if $i=j$. For indices $i_0,\dots,i_k$ the Cayley-Menger determinant is the determinant of the bordered $(k+2)\times(k+2)$ matrix

$$
\operatorname{CM}(p_{i_0},\dots,p_{i_k})=\det\begin{pmatrix}0&1&1&\cdots&1\\1&0&\delta_{i_0i_1}^2&\cdots&\delta_{i_0i_k}^2\\1&\delta_{i_1i_0}^2&0&\cdots&\delta_{i_1i_k}^2\\\vdots&\vdots&\vdots&\ddots&\vdots\\1&\delta_{i_ki_0}^2&\delta_{i_ki_1}^2&\cdots&0\end{pmatrix}.
$$

If points $x_0,\dots,x_k$ of a Euclidean space realize these distances and $V_k$ is the $k$-dimensional volume of their convex hull, then

$$
\operatorname{CM}(p_{i_0},\dots,p_{i_k})=(-1)^{k+1}\,2^k\,(k!)^2\,V_k^2 ,
$$

so that $288\,V^2=\operatorname{CM}$ for a tetrahedron ($k=3$).

**Theorem.** Let $d\ge 1$. $(P,\delta)$ embeds isometrically in $\mathbb{R}^d$, that is, there are $x_0,\dots,x_n\in\mathbb{R}^d$ with $\|x_i-x_j\|=\delta_{ij}$ for all $i,j$, if and only if, after relabeling the points, there is an integer $r$ with $0\le r\le\min(d,n)$ such that

1. $(-1)^{k+1}\operatorname{CM}(p_0,\dots,p_k)>0$ for $1\le k\le r$, and
2. $\operatorname{CM}(p_0,\dots,p_r,p_i)=0$ for every $i>r$, and $\operatorname{CM}(p_0,\dots,p_r,p_i,p_j)=0$ for all $r<i<j\le n$.

In that case every embedding has affine hull of dimension exactly $r$, and the embedding is unique up to isometries of $\mathbb{R}^d$.

## Context

Cayley-Menger determinants convert interatomic distance data into volumes and embeddability tests, and they are the algebraic core of distance geometry methods for molecular structure determination from NMR-derived distances.

## Depends on

None.

## Proof depends on

None.

## Expansion

Set $G_{ij}=\tfrac12(\delta_{0i}^2+\delta_{0j}^2-\delta_{ij}^2)$; row and column operations on the bordered matrix give $\operatorname{CM}(p_0,\dots,p_k)=(-1)^{k+1}2^k\det(G_{ij})_{1\le i,j\le k}$, and embeddability of $\{p_0,\dots,p_k\}$ in $\mathbb{R}^d$ is equivalent to this Gram matrix being positive semidefinite of rank at most $d$. Condition 1 says the leading $r\times r$ Gram block is positive definite (Sylvester's criterion), so $p_0,\dots,p_r$ form a nondegenerate $r$-simplex. Condition 2 says that each one-point extension has zero Schur complement, which places $p_i$ uniquely in the affine span of the simplex, and that each two-point extension has a $2\times2$ Schur complement with zero diagonal and zero determinant, hence zero off-diagonal entry, so the placed points realize $\delta_{ij}$. Necessity takes $p_0,\dots,p_r$ to be a maximal affinely independent subset of an embedding. Needed sub-lemmas: the bordered-determinant identity, the volume formula via the Gram determinant, the Gram-matrix (Schoenberg) embedding criterion, Schur complements, and uniqueness of realizations with a given Gram matrix up to orthogonal maps.

## Sources

- [K. Menger, New foundation of Euclidean geometry, American Journal of Mathematics 53 (1931) 721-745](https://doi.org/10.2307/2371222)
- [L. M. Blumenthal, Theory and Applications of Distance Geometry, Clarendon Press, Oxford (1953), Ch. IV](https://archive.org/details/theoryapplicatio0000blum)
