# The null score test and normalized nonparametric linkage

Consider finitely many independent pedigrees indexed by $i$. In pedigree $i$ the inheritance
vector $v$ has no-linkage law $P_{0i}$ on a finite set $V_i$, and the sharing score
$Z_i:V_i\to\mathbb R$ has null mean zero and variance one. Fix nonnegative weights
$\gamma_i$ with $G=\sum_i\gamma_i^2>0$. For real $\delta$ near zero the linear model uses
masses $P_{0i}(v)(1+\delta\gamma_i Z_i(v))$.

Let $Y_i$ be a finite-valued marker observation. Its conditional probability mass function
$K_i(\cdot\mid v)$ given the inheritance vector $v$ does not depend on $\delta$. Write

$$L_i(\delta;y)=\sum_{v\in V_i} K_i(y\mid v)P_{0i}(v)(1+\delta\gamma_i Z_i(v)).$$

For observations with $L_i(0;y_i)>0$ for every $i$, put
$\bar Z_i(y_i)=\mathbb E_0[Z_i\mid Y_i=y_i]$, the pedigree's nonparametric linkage (NPL)
score. Use the complete-data normalization of the weighted NPL statistic:

$$T(y)=\frac{\sum_i\gamma_i\bar Z_i(y_i)}{\sqrt G}.$$

The score for the natural log likelihood at the null is

$$U(y)=\left.\frac{d}{d\delta}\sum_i\log L_i(\delta;y_i)\right|_{\delta=0}=\sqrt G\,T(y).$$

Under the null, $T(Y)$ has mean zero. The null information $I=\operatorname{Var}_0(U(Y))$
satisfies

$$I=\sum_i\gamma_i^2\mathbb E_0[\bar Z_i(Y_i)^2]=G\operatorname{Var}_0(T(Y))\le G.$$

Equality $I=G$ holds exactly when, for each $i$ with $\gamma_i>0$, the marker data determine
$Z_i$ almost surely under the null. If $I>0$, the signed score statistic is

$$\frac{U(y)}{\sqrt I}=\frac{T(y)}{\sqrt{\operatorname{Var}_0(T(Y))}}.$$

Thus it equals $T(y)$ under complete score information. If $I=0$, both $U$ and $T$ vanish
almost surely and there is no unit-variance score statistic of this form.

## Depends on

- [Inheritance Vector](../inheritance-vector.md)
- [Normalized Score](normalized-score.md)
- [Linear Model](linear-model.md)
- [Likelihood](likelihood.md)
- [Posterior Mean Score](posterior-mean-score.md)

## Proof depends on

- [The linear model has total mass one](sum-linear-model.md)
- [Likelihood under the null](likelihood-zero.md)
- [Exact likelihood under missing data](likelihood-eq.md)
- [The score at `δ = 0`](has-deriv-at-sum-log-zero.md)

## Expansion

Separate the likelihood score identity from the variance of the weighted posterior means.
Distinguish complete score information, partial information and zero information.

## Sources

- L. Ängquist, [*A Unified Discussion on the Concept of Score Functions Used in the Context of Nonparametric Linkage Analysis*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2735957/), Bioinformatics and Biology Insights 2 (2008), 119–132, §2.4, (11), and §2.5, (12) and footnote 16, for standardization under the uniform null, the pedigree NPL score and weighted aggregation.
- The [linear model](linear-model.md) and [posterior mean](posterior-mean-score.md) fix the likelihood and score conventions. The comparison of the two normalizations for arbitrary finite null laws, including the equality criterion, is derived here.
