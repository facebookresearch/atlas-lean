# Variance and standardization of folded estimators

Under the standard neutral model with scaled locus mutation rate $\theta$, let $\eta_i$
be the folded counts in a sample of $n\ge 2$ sequences. All indices range from $1$ to
$\lfloor n/2\rfloor$. Use the [folded coefficients](folded-spectrum-covariances.md)
$\phi_i,\rho_{ij}$, so that $E[\eta_i]=\phi_i\theta$ and
$\operatorname{Cov}(\eta_i,\eta_j)=\mathbf 1_{i=j}\phi_i\theta+\rho_{ij}\theta^2$
with $\mathbf 1_{i=j}$ the indicator of equality. For a real vector $v$, put

$$
Q(v)=\theta\sum_i\frac{v_i^2}{\phi_i}
 +\theta^2\sum_{i,j}\frac{v_i v_j}{\phi_i\phi_j}\rho_{ij}.
$$

Normalize each of two real weight vectors by dividing by its own nonzero sum.
Denote the results by $u,u'$ and put $\Omega^*=u-u'$. The [folded estimator](folded-weighted-estimator.md)
$\hat\theta_u^*$ has expectation $\theta$ and variance $Q(u)$. The difference
$\hat\theta_u^*-\hat\theta_{u'}^*$ has variance $Q(\Omega^*)$. When this last variance
is positive, the standardized difference is the folded test

$$
T^*_{\Omega^*}=\frac{\sum_i \Omega_i^*\eta_i/\phi_i}{\sqrt{Q(\Omega^*)}}.
$$

## Depends on

- [Weighted estimators from the folded spectrum](folded-weighted-estimator.md)
- [Covariances of the folded frequency classes](folded-spectrum-covariances.md)

## Proof depends on

- [Expected folded site frequency spectrum under Kingman's coalescent](../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/integral-folded-count-kingman.md)
- [Variance of a linear combination as a double sum of covariances](../../coalescent-theory/site-frequency-spectrum/covariances-of-the-site-frequency-spectrum/variance-sum-eq-sum-covariance.md)

## Sources

- G. Achaz, *Frequency spectrum neutrality tests: one for all and all for one*, Genetics 183 (2009), 249–258, [author manuscript of 21 July 2009](https://smile.cnrs.fr/people/achaz/achaz_hdr.pdf#page=119), pp. 7–8, Eqs. (10)–(16) and the coefficients following (16).
