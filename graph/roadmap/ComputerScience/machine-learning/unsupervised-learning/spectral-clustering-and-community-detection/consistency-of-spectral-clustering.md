# Consistency of spectral clustering

As the sample grows, eigenvectors of the normalized graph Laplacian, extended to functions, normalized and with aligned signs, converge for simple eigenvalues other than $1$, while for unnormalized spectral clustering convergence is guaranteed only for simple isolated eigenvalues outside the range of the degree function.

**Theorem (von Luxburg–Belkin–Bousquet).** Let $X_1,X_2,\dots$ be i.i.d. from a probability measure $P$ on a compact metric space $\mathcal X$, and let $k:\mathcal X\times\mathcal X\to\mathbb R$ be a continuous symmetric similarity function with $k\ge\ell>0$. Form $K_n=(k(X_i,X_j))_{i,j\le n}$, degrees $d_i=\sum_jk(X_i,X_j)$, and the normalized and unnormalized Laplacians $L_n'=I-D_n^{-1/2}K_nD_n^{-1/2}$ and $\frac1n(D_n-K_n)$. Let $d(x)=\int k(x,y)\,dP(y)$, with range $\operatorname{rg}(d)=d(\mathcal X)$, and consider on $C(\mathcal X)$ the limit operators

$$
U'f(x)=f(x)-\int\frac{k(x,y)}{\sqrt{d(x)d(y)}}f(y)\,dP(y),\qquad Uf(x)=d(x)f(x)-\int k(x,y)f(y)\,dP(y).
$$

1. (normalized) For every eigenvalue $\lambda\ne1$ of $U'$ that is simple (one-dimensional eigenspace), the corresponding eigenvectors of $L_n'$, extended to functions on $\mathcal X$ by the eigenvalue equation and normalized to sup norm $1$, converge almost surely in sup norm, up to sign, to an eigenfunction of $U'$.
2. (unnormalized) The same holds for every simple isolated eigenvalue $\lambda$ of $U$ with $\lambda\notin\operatorname{rg}(d)$. For eigenvalues in $\operatorname{rg}(d)$ no such guarantee holds: the source exhibits examples in which the corresponding eigenvectors of the unnormalized Laplacian fail to converge or concentrate on single points.
3. (partitions) Consequently, the partitions produced by applying a fixed clustering rule (such as thresholding or k-means) to the leading eigenvectors, normalized as above and with aligned signs, converge to the partition obtained from the limit eigenfunctions, in the sense that the $P$-measure of the set where the two partitions disagree tends to zero, provided the rule is continuous at the limit (for thresholding: the limit eigenfunctions place no mass of $P$ exactly at the threshold).

## Expansion

Express Laplacian eigenproblems through integral operators on $C(\mathcal X)$ built from the empirical measure. Show collectively compact convergence of the integral parts of the empirical operators to the integral parts of the limit operators, together with uniform convergence of the degree functions, using uniform laws of large numbers over function classes induced by $k$. The full operators, the identity or a multiplication operator minus an integral operator, need not be collectively compact. Apply perturbation theory for collectively compact operators to obtain convergence of isolated eigenvalues and eigenvectors away from the part of the spectrum produced by the multiplication operator $f\mapsto df$ (which, for the normalized operator, reduces to the single point $1$). Deduce partition convergence where the clustering rule is stable.

## Depends on

- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](../../../../Topology/algebraic-topology/topological-data-analysis/graph-laplacians-and-manifold-learning/geometric-graph-laplacians.md)

## Proof depends on

- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](../../../../Topology/algebraic-topology/topological-data-analysis/graph-laplacians-and-manifold-learning/geometric-graph-laplacians.md)

## Sources

- U. von Luxburg, M. Belkin and O. Bousquet, *Consistency of spectral clustering*, Annals of Statistics 36(2) (2008), main theorems for normalized and unnormalized spectral clustering. <https://doi.org/10.1214/009053607000000640>
