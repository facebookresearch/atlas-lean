# Robust inference with approximate knockoffs

When knockoffs are built from an estimated covariate distribution, the false discovery rate of the knockoff filter exceeds the target by at most a factor $e^\varepsilon$ plus the probability that an observed Kullback–Leibler deviation exceeds $\varepsilon$.

Let knockoffs $\tilde X$ be generated from $X$ without using $Y$ so that $(X,\tilde X)$ is swap-exchangeable under an estimated law $Q_X$ of $X$ (true law $P_X$), let statistics $W_j=w_j([X,\tilde X],Y)$ be antisymmetric (swapping $X_j$ and $\tilde X_j$ flips the sign of $W_j$), let $\hat S$ be the knockoff+ selection at level $q$, let $P_j,Q_j$ be the true and estimated conditional laws of $X_j$ given $X_{-j}$, and for null $j$ let $\widehat{\mathrm{KL}}_j=\sum_i\log\frac{P_j(X_{ij}\mid X_{i,-j})\,Q_j(\tilde X_{ij}\mid X_{i,-j})}{Q_j(X_{ij}\mid X_{i,-j})\,P_j(\tilde X_{ij}\mid X_{i,-j})}$.

**Theorem (Barber, Candès and Samworth, 2020).** Under the hypotheses above, for every $\varepsilon\ge0$,

$$
\mathbb{E}\Bigl[\frac{|\hat S\cap\mathcal{H}_0|}{|\hat S|\vee1}\,\mathbb{1}\Bigl\{\max_{j\in\mathcal{H}_0}\widehat{\mathrm{KL}}_j\le\varepsilon\Bigr\}\Bigr]\le q\,e^{\varepsilon},\qquad \mathrm{FDR}\le q\,e^{\varepsilon}+\Pr\Bigl(\max_{j\in\mathcal{H}_0}\widehat{\mathrm{KL}}_j>\varepsilon\Bigr).
$$

Exact knockoffs ($Q_X=P_X$) give $\widehat{\mathrm{KL}}_j=0$ and recover the bound $q$; the guarantee is on the false discovery rate, not on a realized false discovery proportion.

## Depends on

None.

## Proof depends on

- [FDR control by knockoff+](../../../../Probability/hypothesis-testing/knockoff-filter/integral-false-discovery-proportion-knoc.md)
- [Benjamini–Hochberg FDR control](../../../../Probability/hypothesis-testing/benjamini-hochberg-procedure/integral-false-discovery-proportion-bh-r.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Approximate knockoffs from an estimated law.
2. Per-variable KL divergence and its effect on sign flips.
3. FDR inflation bound.

## Sources

- [R. F. Barber, E. J. Candes and R. J. Samworth, *Robust inference with knockoffs*, Annals of Statistics 48 (2020), 1409-1431](https://doi.org/10.1214/19-AOS1852)
