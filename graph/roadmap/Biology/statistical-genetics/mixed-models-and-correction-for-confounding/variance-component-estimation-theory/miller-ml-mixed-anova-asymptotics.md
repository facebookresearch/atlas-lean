# Miller's asymptotic normality of variance-component MLEs

In mixed ANOVA models, maximum-likelihood estimators of variance components, each normalized by its own rate, are consistent, jointly asymptotically normal and asymptotically efficient.

Let $y=X\beta+\sum_{i=1}^{c}U_ib_i+e$ be a Gaussian mixed ANOVA model with interior true parameter ($\sigma_0^2>0$, $\sigma_i^2>0$), let $\nu_i$ be the rank of $U_i$ after removing the column space of $X$ (the effective number of levels of factor $i$), $\nu_0=n-\operatorname{rank}[X,U_1,\dots,U_c]$, assume $\nu_i\to\infty$ for $i=0,\dots,c$, and assume Miller's design condition that the Fisher information normalized by $D_n=\operatorname{diag}(\nu_0,\dots,\nu_c)$, $D_n^{-1/2}\mathcal{I}_nD_n^{-1/2}$, converges to a positive definite matrix $J$.

**Theorem (Miller, 1977).** Under the hypotheses above the maximum-likelihood estimators satisfy, in distribution,

$$
\bigl(\sqrt{\nu_i}\,(\hat\sigma_i^2-\sigma_i^2)\bigr)_{i=0}^{c}\Rightarrow N\bigl(0,J^{-1}\bigr),
$$

jointly with asymptotic normality of $\hat\beta$, and the estimators are asymptotically efficient.

## Depends on

None.

## Proof depends on

- [Fisher information is the second moment of the score](../../../../Probability/statistical-estimation/asymptotic-normality-of-maximum-likelihood/integral-score-sq.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Component-specific normalizing rates.
2. Expansion of the score with heterogeneous rates.
3. Joint asymptotic normality and efficiency.

## Sources

- [J. J. Miller, *Asymptotic properties of maximum likelihood estimates in the mixed model of the analysis of variance*, Annals of Statistics 5 (1977), 746-762](https://doi.org/10.1214/aos/1176343897)
