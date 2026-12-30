# Admissible weight contrasts and folded versions of neutrality tests

Under the standard neutral model with an outgroup, a [general linear neutrality test](../linear-and-optimal-neutrality-tests/general-linear-neutrality-tests-and-weight-consistent-scaling.md) is the standardized difference of two estimators $\hat\theta_\omega = \sum_{i=1}^{n-1} \omega_i\, i\,\xi_i$ and $\hat\theta_{\omega'}$ with $\sum_i \omega_i = \sum_i \omega'_i = 1$, determined by the contrast $\Omega = \omega - \omega'$, whose entries sum to $0$; the classical estimators are such linear combinations, with their weight vectors listed in Achaz (2009, Table 1). The test is defined only when this contrast has positive variance, which excludes in particular $\Omega = 0$, that is, $\omega = \omega'$. If both weight vectors are nonnegative, as for the classical estimators, the positive entries of $\Omega$ sum to at most $1$ and the negative entries to at least $-1$; conversely, every nonzero vector with zero sum and positive part at most $1$ is such a difference of two nonnegative normalized weight vectors, and it defines a neutrality test whenever its variance, computed from the covariances of the spectrum (Achaz 2009, Equation 7), is positive. Without an outgroup the same construction applies to the folded spectrum $\eta$ (Equations 11–17). An unfolded weight vector can be used on folded data exactly when the weight $i\omega_i$ on $\xi_i$ equals the weight $(n - i)\omega_{n-i}$ on $\xi_{n-i}$, that is, when $i\omega_i$ is symmetric about $n/2$ (Equations 18–20); the folded weights are then the sums of the two pooled unfolded weights. Achaz notes that Fay and Wu (2000) did not give the variance of their statistic $H$; in this framework it follows from Equation 7, and the statistic needs polarized data, since $\theta_H$ weights $\xi_i$ in proportion to $i^2$ and is not symmetric.

## Depends on

- [General linear neutrality tests and weight-consistent scaling](../linear-and-optimal-neutrality-tests/general-linear-neutrality-tests-and-weight-consistent-scaling.md)
- [Achaz's weighted estimator of $\theta$](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/theta-weighted.md)
- [Achaz's estimator is unbiased under Kingman's coalescent](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/integral-theta-weighted-kingman.md)
- [Variance of a weighted SFS estimator](../../coalescent-theory/site-frequency-spectrum/covariances-of-the-site-frequency-spectrum/variance-theta-weighted-kingman.md)
- [Fay and Wu's $\theta_H$](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/theta-h.md)
- [Fay and Wu's H statistic](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/fay-wu-h.md)
- [Fay and Wu's H has mean zero at constant size](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/integral-fay-wu-h.md)

## Proof depends on

- [A test from two estimators](../linear-and-optimal-neutrality-tests/linear-neutrality-test-sub.md)
- [Weights of classical spectrum estimators and tests](classical-neutrality-weights.md)
- [Contrasts of nonnegative normalized weights](nonnegative-weight-contrasts.md)
- [Folded site frequency spectrum](../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/folded-count.md)
- [Weighted estimators from the folded spectrum](folded-weighted-estimator.md)
- [Covariances of the folded frequency classes](folded-spectrum-covariances.md)
- [Variance and standardization of folded estimators](folded-neutrality-test.md)
- [When an unfolded weight vector can be folded](foldable-spectrum-weights.md)
- [Fay and Wu's standardized test](../linear-and-optimal-neutrality-tests/linear-neutrality-test-fay-wu-h.md)
- [Variance of Fay and Wu's numerator and its estimate from segregating sites](fay-wu-h-variance.md)

## Sources

- G. Achaz, *Frequency spectrum neutrality tests: one for all and all for one*, Genetics 183 (2009), 249–258, [author manuscript of 21 July 2009 in the habilitation thesis](https://smile.cnrs.fr/people/achaz/achaz_hdr.pdf#page=113), manuscript pp. 3–9 (Eq. (1) and the estimator pairs following it, Eqs. (2)–(9) for unfolded weights, (10)–(16) for folded weights, (17)–(20) for conversion), p. 15 (Discussion of $h$) and p. 24 (Table 1, weights).
- G. Achaz, Frequency spectrum neutrality tests: one for all and all for one, Genetics 183 (2009), 249–258, Model (Equations 1, 5–20) and Table 1. <https://doi.org/10.1534/genetics.109.104042>
