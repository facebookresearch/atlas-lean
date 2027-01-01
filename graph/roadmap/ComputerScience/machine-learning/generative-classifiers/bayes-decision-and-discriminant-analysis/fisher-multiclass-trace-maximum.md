# Maximum of Fisher's multiclass trace criterion

Let $K\ge 2$ and $p\ge 1$ be integers. Let $S_B$ be the between-class scatter matrix of $K$ means in $\mathbb R^p$ with positive class probabilities summing to one. Let $S_W$ be a real symmetric positive definite $p\times p$ within-class matrix. Fix an integer $1\le r\le\operatorname{rank}(S_B)$. If $S_B=0$, no such $r$ exists and the statement is vacuous.

Choose a basis $v_1,\ldots,v_p$ of generalized eigenvectors with eigenvalues $\lambda_1\ge\cdots\ge\lambda_p$, counted with multiplicity. For $1\le i,j\le p$ require

$$
S_Bv_i=\lambda_i S_Wv_i,\qquad
v_i^\top S_Wv_j=\begin{cases}1&i=j,\\0&i\ne j.\end{cases}
$$

Over all real $p\times r$ matrices $W$ of rank $r$, Fisher's trace criterion has maximum

$$
\max_{\operatorname{rank}(W)=r}
\operatorname{tr}\!\left((W^\top S_W W)^{-1}W^\top S_B W\right)
=\sum_{i=1}^r\lambda_i.
$$

Any basis of $\operatorname{span}\{v_1,\ldots,v_r\}$ can serve as the columns of a maximizing $W$. This holds for every choice of the ordered eigenbasis, including ties at the cutoff.

## Depends on

- [Weighted mean](../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)
- [Weighted scatter matrix](../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-scatter.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

- [Simultaneous diagonalization by congruence](../../../../LinearAlgebra/bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/simultaneous-diagonalization-pos-def.md)
- [Existence of the reduced QR factorization](../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/exists-qr.md)
- [Trace of a product in either order](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md)
- [Ky Fan maximum principle (upper bound)](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/ky-fan-s-trace-maximum-principle/trace-le-sum-eigenvalues.md)
- [Is Greatest trace](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/ky-fan-s-trace-maximum-principle/is-greatest-trace.md)

## Related topics

- [Rank bound for between-class scatter](between-class-scatter-rank.md)
- [Equality case of the matched-filter bound](../../../../LinearAlgebra/positive-definite-matrices/matched-filter-signal-to-noise-bound/matched-snr-eq-dot-product-inv-mul-vec-i.md)

## Sources

- M. Loog, [*A Complete Characterization of a Family of Solutions to a Generalized Fisher Criterion*](https://www.jmlr.org/papers/volume8/loog07a/loog07a.pdf), Journal of Machine Learning Research 8 (2007), §1, p. 2121: the classical criterion $F$ with class priors and a leading generalized eigenbasis.
- P. Howland, M. Jeon and H. Park, [*Structure Preserving Dimension Reduction for Clustered Text Data Based on the Generalized Singular Value Decomposition*](https://faculty.cc.gatech.edu/~hpark/papers/39366.pdf), SIAM Journal on Matrix Analysis and Applications 25(1) (2003), §2, pp. 169–170: the full-column-rank reduction of $J_1$ to an orthonormal frame and invariance under a change of basis.
- X. Liang, L. Wang, L.-H. Zhang and R.-C. Li, [*On generalizing trace minimization principles*](https://archive.ymsc.tsinghua.edu.cn/pacm_download/278/12759-liwz2023.pdf), Linear Algebra and its Applications 656 (2023), (2.1), Theorem 2.1, (2.3) and the maximization remark, pp. 486–488, proof (4.4)–(4.7), pp. 493–494: the eigenvalue sum and attaining frame for the normalized problem with $D=I_r$.
- Canonical discriminant functions: C. R. Rao, [*The Utilization of Multiple Measurements in Problems of Biological Classification*](https://doi.org/10.1111/j.2517-6161.1948.tb00008.x), Journal of the Royal Statistical Society Series B 10(2) (1948), pp. 159–193 (not read; unverified).
- Two-class discriminant function: R. A. Fisher, [*The Use of Multiple Measurements in Taxonomic Problems*](https://doi.org/10.1111/j.1469-1809.1936.tb02137.x), Annals of Eugenics 7(2) (1936), pp. 179–188 (not read; unverified).
