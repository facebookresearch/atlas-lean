# Lande's evolution of sexual dimorphism in polygenic characters

Homologous male and female characters evolve under a joint genetic covariance matrix; with matched selection widths, dimorphism approaches its optimum at a rate proportional to one minus the cross-sex genetic correlation.

Let $z_m,z_f$ be homologous autosomal characters with constant additive covariance $\begin{pmatrix}G&rG\\rG&G\end{pmatrix}$, $G>0$, $|r|<1$, the same phenotypic variance $P\ge G$ in both sexes, and Gaussian stabilizing selection in each sex toward $\theta_m,\theta_f$ with the same width $\omega^2>0$, so that $\beta_s=(\theta_s-\bar z_s)/(\omega^2+P)$.

**Theorem (Lande, 1980).** Under the hypotheses above

$$
\begin{pmatrix}\Delta\bar z_m\\ \Delta\bar z_f\end{pmatrix}=\frac12\begin{pmatrix}G&rG\\rG&G\end{pmatrix}\begin{pmatrix}\beta_m\\ \beta_f\end{pmatrix},\qquad \Delta d=\frac{(1-r)G}{2(\omega^2+P)}\bigl(\theta_m-\theta_f-d\bigr),
$$

where $d=\bar z_m-\bar z_f$; the common mean moves at rate $(1+r)G/(2(\omega^2+P))$. Both rates lie in $(0,1)$, so the means converge to $(\theta_m,\theta_f)$: dimorphism is slow when $r$ is near $+1$ and common movement is slow when $r$ is near $-1$. With unequal widths or variances the eigenvectors are no longer $(1,\pm1)$.

## Depends on

None.

## Proof depends on

- [Lande's multivariate response, genetic-covariance form](../../lande-s-selection-gradient/selected-shift-breeding-eq-genetic-cov.md)
- [Lande's equation for multivariate traits](../../lande-s-selection-gradient/selection-differential-mv-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Sex-limited expression and the cross-sex covariance B.
2. Two-sex Lande equation with autosomal inheritance factor 1/2.
3. Fast-slow eigen-decomposition and rate of dimorphism evolution.

## Sources

- [R. Lande, *Sexual dimorphism, sexual selection, and adaptation in polygenic characters*, Evolution 34 (1980), 292-305](https://doi.org/10.1111/j.1558-5646.1980.tb04817.x)
