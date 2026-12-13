# Henderson's Method III unbiased variance component estimation

For unbalanced mixed models with centred, uncorrelated random effects, equating sequential reductions in sums of squares and the residual sum of squares to their expectations gives a triangular linear system whose solution is unbiased for the variance components.

Let $y=X\beta+\sum_{i=1}^{c}Z_iu_i+e$ with fixed design matrices, mutually uncorrelated centred random vectors $u_i$ with $\operatorname{Cov}(u_i)=\sigma_i^2I$ and $e$ with $\operatorname{Cov}(e)=\sigma_0^2I$; let $P_i$ be the orthogonal projector onto the column space of $F_i=[X,Z_1,\dots,Z_i]$ ($F_0=X$), $r_i=\operatorname{rank}F_i$, $M_i=P_i-P_{i-1}$, $R_i=y^\top M_iy$ and $\mathrm{SSE}=y^\top(I-P_c)y$; assume $r_0<r_1<\dots<r_c<n$.

**Theorem (Henderson, 1953).** Under the hypotheses above

$$
\mathbb{E}R_i=\sum_{j=i}^{c}\operatorname{tr}\bigl(Z_j^\top M_iZ_j\bigr)\sigma_j^2+(r_i-r_{i-1})\sigma_0^2,\qquad \mathbb{E}\,\mathrm{SSE}=(n-r_c)\sigma_0^2,
$$

with $\operatorname{tr}(Z_i^\top M_iZ_i)>0$; hence equating $R_1,\dots,R_c,\mathrm{SSE}$ to these expectations gives an upper-triangular nonsingular system whose solution is unbiased for $(\sigma_1^2,\dots,\sigma_c^2,\sigma_0^2)$. The fixed effects drop out because $M_iX=0$ and $(I-P_c)X=0$, and terms with $j<i$ vanish because $M_iZ_j=0$.

## Depends on

None.

## Proof depends on

- [Expected quadratic form of an error vector with scalar second moments](../../../../Probability/linear-models-multivariate/ordinary-least-squares/unbiasedness-of-rss-n-k-in-the-gaussian-free-cla/integral-dot-product.md)
- [Residual as projection onto the orthogonal complement](../principal-component-correction-for-stratificatio/adjusted-eq-star-projection-orthogonal.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reductions in sums of squares for nested model fits.
2. Expected reductions as linear functions of variance components.
3. Unbiasedness and invariance to fixed effects.

## Sources

- [C. R. Henderson, *Estimation of variance and covariance components*, Biometrics 9 (1953), 226-252](https://doi.org/10.2307/3001853)
- [S. R. Searle, G. Casella and C. E. McCulloch, Variance Components, Wiley (1992)](https://doi.org/10.1002/9780470316856)
