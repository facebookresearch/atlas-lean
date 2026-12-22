# Johnstone-Lu inconsistency of PCA in high dimensions

In the single-spike covariance model with $p/n\to c>0$, the leading sample eigenvector has a limiting squared cosine with the truth below one, and is asymptotically orthogonal to it below the threshold $\omega=\sqrt c$.

**Theorem (Johnstone–Lu; Paul).** Let $x_i=v_i\rho+\sigma z_i\in\mathbb R^p$, $i=1,\dots,n$, with $v_i\sim N(0,1)$ and $z_i\sim N(0,I_p)$ all independent, $\rho\in\mathbb R^p\setminus\{0\}$ and $\sigma>0$, so the population covariance is $\sigma^2I_p+\rho\rho^\top$ with leading eigenvector $\rho/\|\rho\|$. Let $\hat\rho$ be a unit leading eigenvector of the sample covariance $\frac1n\sum_ix_ix_i^\top$, and suppose $p=p(n)$ with $p/n\to c\in(0,\infty)$ while $\omega=\|\rho\|^2/\sigma^2$ is fixed. Then, almost surely,

$$
\frac{\langle\hat\rho,\rho\rangle^2}{\|\rho\|^2}\to R^2(\omega,c)=\frac{(\omega^2-c)_+}{\omega^2+c\,\omega}.
$$

Hence standard PCA is inconsistent whenever $c>0$, and $\hat\rho$ is asymptotically orthogonal to $\rho$ when $\omega\le\sqrt c$. In contrast, if $\rho$ is sparse in a known basis, PCA applied to the $k$ coordinates of largest sample variance is consistent under suitable sparsity conditions even when $p\gg n$.

## Expansion

Reduce to the spiked sample covariance and use the BBP-type characterization of the top eigenvalue: above the threshold it separates from the Marchenko–Pastur bulk. Express the eigenvector overlap via a resolvent identity, $\langle\hat\rho,\rho\rangle^2$ in terms of a Stieltjes transform of the bulk evaluated at the outlier, and compute its almost sure limit. Below the threshold, show the top eigenvalue sticks to the bulk edge and the overlap vanishes. For the sparse part, prove that coordinate selection by sample variance keeps the signal coordinates with high probability and apply PCA in fixed dimension.

## Depends on

- [Hotelling's characterization of the principal axes](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Johnstone's Tracy–Widom limit](../../../../Probability/high-dimensional-probability/random-matrices/johnstone-largest-eigenvalue-tracy-widom.md)

## Proof depends on

- [Hotelling's characterization of the principal axes](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Johnstone's Tracy–Widom limit](../../../../Probability/high-dimensional-probability/random-matrices/johnstone-largest-eigenvalue-tracy-widom.md)

## Sources

- I. M. Johnstone and A. Y. Lu, *On consistency and sparsity for principal components analysis in high dimensions*, Journal of the American Statistical Association 104(486) (2009), main theorems on inconsistency and consistency after selection. <https://doi.org/10.1198/jasa.2009.0121>
- D. Paul, *Asymptotics of sample eigenstructure for a large dimensional spiked covariance model*, Statistica Sinica 17(4) (2007), eigenvector limit theorems. [https://www3.stat.sinica.edu.tw/statistica/j17n4/j17n418/j17n418.html](https://www3.stat.sinica.edu.tw/statistica/j17n4/j17n418/j17n418.html)
