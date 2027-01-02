# Johnstone-Lu inconsistency of PCA in high dimensions

In the single-spike covariance model with $p/n\to c>0$, the leading sample eigenvector has a limiting squared cosine with the truth below one, and is asymptotically orthogonal to it below the threshold $\omega=\sqrt c$.

**Theorem (Johnstone–Lu; Paul).** Let $x_i=v_i\rho+\sigma z_i\in\mathbb R^p$, $i=1,\dots,n$, with $v_i\sim N(0,1)$ and $z_i\sim N(0,I_p)$ all independent, $\rho\in\mathbb R^p\setminus\{0\}$ and $\sigma>0$, so the population covariance is $\sigma^2I_p+\rho\rho^\top$ with leading eigenvector $\rho/\|\rho\|$. Let $\hat\rho$ be a unit leading eigenvector of the sample covariance $\frac1n\sum_ix_ix_i^\top$, and suppose $p=p(n)$ with $p/n\to c\in(0,\infty)$ while $\omega=\|\rho\|^2/\sigma^2$ is fixed. Then, almost surely,

$$
\frac{\langle\hat\rho,\rho\rangle^2}{\|\rho\|^2}\to R^2(\omega,c)=\frac{(\omega^2-c)_+}{\omega^2+c\,\omega}.
$$

Hence standard PCA is inconsistent whenever $c>0$, and $\hat\rho$ is asymptotically orthogonal to $\rho$ when $\omega\le\sqrt c$. In contrast, if $\rho$ is sparse in a known basis, PCA applied to the $k$ coordinates of largest sample variance is consistent under suitable sparsity conditions even when $p\gg n$.

## Expansion


The sparse case uses the coordinate sample-variance law and Johnstone–Lu’s consistency theorem for PCA after screening against the known noise variance. The cutoff determines how many coordinates are retained; the theorem does not require a fixed number of coordinates or exact support recovery. For the dense case, derive the eigenvector overlap from the spiked covariance resolvent and evaluate its limit at the separated eigenvalue above the threshold. At and below the threshold, show that the top eigenvalue stays at the bulk edge and that the overlap vanishes.

## Depends on

- [Hotelling's characterization of the principal axes](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Johnstone's Tracy–Widom limit](../../../../Probability/high-dimensional-probability/random-matrices/johnstone-largest-eigenvalue-tracy-widom.md)

## Proof depends on

- [Hotelling's characterization of the principal axes](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Johnstone's Tracy–Widom limit](../../../../Probability/high-dimensional-probability/random-matrices/johnstone-largest-eigenvalue-tracy-widom.md)
- [Johnstone–Lu consistency of variance-screened sparse PCA](variance-screened-sparse-pca-consistency.md)

## Sources

- I. M. Johnstone and A. Y. Lu, *On consistency and sparsity for principal components analysis in high dimensions*, Journal of the American Statistical Association 104(486) (2009), main theorems on inconsistency and consistency after selection. <https://doi.org/10.1198/jasa.2009.0121>
- D. Paul, *Asymptotics of sample eigenstructure for a large dimensional spiked covariance model*, Statistica Sinica 17(4) (2007), eigenvector limit theorems. [https://www3.stat.sinica.edu.tw/statistica/j17n4/j17n418/j17n418.html](https://www3.stat.sinica.edu.tw/statistica/j17n4/j17n418/j17n418.html)
