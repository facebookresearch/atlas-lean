# Independent hypothesis weighting

Learning hypothesis weights from an informative covariate with censored cross-weighting gives a weighted Benjamini–Hochberg procedure with finite-sample false discovery rate control under independence.

Let p-values $p_i$ and covariates $X_i$, $i=1,\dots,m$, be such that null p-values are super-uniform and independent of each other, of the non-null p-values and of all covariates; split the hypotheses into folds and, for a censoring level $\tau\in(0,1]$, let the weights $w_i\ge0$ of fold $k$ be functions only of all covariates and of the censored p-values $p_l\mathbb{1}\{p_l>\tau\}$ of hypotheses $l$ outside fold $k$, with the weights in each fold averaging at most one.

**Theorem (Ignatiadis and Huber, 2021).** Under the hypotheses above, for $\alpha\in(0,1)$ the censored weighted Benjamini–Hochberg procedure, which rejects $H_i$ exactly when $w_i>0$ and $p_i\le\min(\tau,\alpha w_i\hat R/m)$ with

$$
\hat R=\max\Bigl(\{0\}\cup\Bigl\{k\in\{1,\dots,m\}:\ \#\{i:\ w_i>0,\ p_i\le\min(\tau,\alpha w_ik/m)\}\ge k\Bigr\}\Bigr),
$$

satisfies $\mathrm{FDR}\le\alpha$. Hypotheses with $w_i=0$ neither count toward $\hat R$ nor are rejected. Power depends on how well the learned weights approximate the oracle covariate-dependent weights; no power guarantee is claimed here.

## Depends on

None.

## Proof depends on

- [Benjamini–Hochberg FDR control](../../../../Probability/hypothesis-testing/benjamini-hochberg-procedure/integral-false-discovery-proportion-bh-r.md)
- [Weighted Bonferroni procedure](../../association-tests/two-stage-genome-wide-association-designs/genome-wide-scans-meta-analysis-and-multiple-testing/multiple-testing-and-false-discovery-rate/weighted-bonferroni-procedure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Covariate-informed weights and independence under the null.
2. Cross-weighting construction.
3. Finite-sample FDR control and asymptotic optimality.

## Sources

- [N. Ignatiadis and W. Huber, *Covariate powered cross-weighted multiple testing*, Journal of the Royal Statistical Society Series B 83 (2021), 720-751](https://doi.org/10.1111/rssb.12411)
