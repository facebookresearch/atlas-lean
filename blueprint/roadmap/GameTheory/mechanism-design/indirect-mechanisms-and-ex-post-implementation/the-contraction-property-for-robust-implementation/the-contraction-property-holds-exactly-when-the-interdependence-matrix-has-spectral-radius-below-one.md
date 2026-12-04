# The contraction property holds exactly when the interdependence matrix has spectral radius below one

In an [aggregator environment](aggregator-environments-with-strict-single-crossing.md) with linear aggregators in which every $\Theta_i$ is a compact interval of positive length, the aggregators satisfy the [contraction property](strict-ex-post-incentive-compatibility-and-the-contraction-property.md) if and only if the spectral radius of the interdependence matrix $\Gamma$ is less than $1$.

## Proof sketch

By [the linear characterization](the-contraction-property-for-linear-aggregators.md) the contraction property says that no nonzero $c \ge 0$ satisfies $\Gamma c \ge c$. By Farkas' lemma this is equivalent to the existence of $d \ge 0$ with $\Gamma^{\mathsf T} d < d$ componentwise; such a $d$ is positive, and the subinvariance bound for nonnegative matrices gives spectral radius $\rho(\Gamma) = \rho(\Gamma^{\mathsf T})$ $\le \max_i (\Gamma^{\mathsf T} d)_i / d_i < 1$. Conversely, if $\rho(\Gamma) < 1$ then $d = (I - \Gamma^{\mathsf T})^{-1}\mathbf 1$ $= \sum_{n \ge 0} (\Gamma^{\mathsf T})^n \mathbf 1$ is positive with $\Gamma^{\mathsf T} d = d - \mathbf 1 < d$.

## Depends on

- [Aggregator environments with strict single crossing](aggregator-environments-with-strict-single-crossing.md)
- [Strict ex post incentive compatibility and the contraction property](strict-ex-post-incentive-compatibility-and-the-contraction-property.md)

## Proof depends on

- [The contraction property for linear aggregators](the-contraction-property-for-linear-aggregators.md)

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Implementation in Direct Mechanisms", Review of Economic Studies 76(4) (2009), 1175–1204, doi:10.1111/j.1467-937X.2009.00553.x, Section 6, Proposition 1 (p. 1192); proof in Appendix A, Lemma 2 and the proof of Proposition 1 (pp. 1201–1202).
