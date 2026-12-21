# Fisher's linear discriminant maximizes the between-to-within class variance ratio

Fisher's discriminant direction $\Sigma_W^{-1}(\mu_1-\mu_0)$ uniquely maximizes the ratio of between-class to within-class variance of a one-dimensional projection.

**Theorem (Fisher's linear discriminant).** Let $\mu_0,\mu_1\in\mathbb R^p$ with $\mu_1\ne\mu_0$, and let $\Sigma_W\in\mathbb R^{p\times p}$ be symmetric positive definite. For $w\in\mathbb R^p\setminus\{0\}$ put

$$
J(w)=\frac{\big(w^\top(\mu_1-\mu_0)\big)^2}{w^\top\Sigma_W w}.
$$

Then $J$ is maximized exactly on the nonzero multiples of $w^*=\Sigma_W^{-1}(\mu_1-\mu_0)$, with maximum $(\mu_1-\mu_0)^\top\Sigma_W^{-1}(\mu_1-\mu_0)$. More generally, for $K$ classes with between-class scatter $S_B=\sum_k\pi_k(\mu_k-\bar\mu)(\mu_k-\bar\mu)^\top$ ($\pi_k>0$, $\sum_k\pi_k=1$, $\bar\mu=\sum_k\pi_k\mu_k$) and $r\le\operatorname{rank}S_B\le K-1$, the maximum of $\operatorname{tr}\big((W^\top S_W W)^{-1}W^\top S_B W\big)$ over full-rank $W\in\mathbb R^{p\times r}$, with $S_W=\Sigma_W$, is the sum of the $r$ largest generalized eigenvalues of the pencil $(S_B,S_W)$, attained when the columns of $W$ span the corresponding generalized eigenvectors.

## Expansion

Reduce to a Rayleigh quotient by the change of variables $v=\Sigma_W^{1/2}w$, so $J(w)=(v^\top a)^2/\|v\|^2$ with $a=\Sigma_W^{-1/2}(\mu_1-\mu_0)$, and apply the Cauchy–Schwarz equality case. For $K$ classes, whiten by $\Sigma_W^{-1/2}$ and apply the Ky Fan trace maximum principle to the whitened between-class scatter, noting its rank is at most $K-1$ because the weighted centered means sum to zero.

## Depends on

- [Linear discriminant of a class](../gaussian-discriminant-analysis/discriminant.md)
- [Rayleigh quotient of a matrix](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh.md)

## Proof depends on

- [Linear discriminant of a class](../gaussian-discriminant-analysis/discriminant.md)
- [Rayleigh quotient of a matrix](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh.md)
- [Ky Fan maximum principle (upper bound)](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/ky-fan-s-trace-maximum-principle/trace-le-sum-eigenvalues.md)

## Sources

- R. A. Fisher, *The use of multiple measurements in taxonomic problems*, Annals of Eugenics 7(2) (1936), derivation of the discriminant function. <https://doi.org/10.1111/j.1469-1809.1936.tb02137.x>
- C. R. Rao, *The utilization of multiple measurements in problems of biological classification*, Journal of the Royal Statistical Society Series B 10(2) (1948), canonical discriminant functions. <https://doi.org/10.1111/j.2517-6161.1948.tb00008.x>
