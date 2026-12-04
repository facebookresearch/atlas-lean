# Contraction in symmetric, common-interest and cyclic models

In an [aggregator environment](aggregator-environments-with-strict-single-crossing.md) with linear aggregators in which every $\Theta_i$ is a compact interval of positive length:

1. if $\gamma_{ij} = \gamma$ for all $i \neq j$, the aggregators satisfy the [contraction property](strict-ex-post-incentive-compatibility-and-the-contraction-property.md) if and only if $|\gamma| < 1/(I - 1)$; in particular, with common interests, $\gamma = 1$, it fails for every $I \ge 2$;
2. if $\gamma_{ij}$ depends only on $(i - j) \bmod I$, say $\gamma_{ij} = \gamma_{(i-j) \bmod I}$, the aggregators satisfy the contraction property if and only if $\sum_{j \neq i} |\gamma_{(i - j) \bmod I}| < 1$.

## Proof sketch

In both cases $\Gamma$ is a nonnegative matrix whose rows all have the same sum, $(I - 1)|\gamma|$ in the first and $\sum_{j \neq i} |\gamma_{(i-j) \bmod I}|$ in the second, so its spectral radius equals that row sum, and [the spectral criterion](the-contraction-property-holds-exactly-when-the-interdependence-matrix-has-spectral-radius-below-one.md) applies.

## Depends on

- [Aggregator environments with strict single crossing](aggregator-environments-with-strict-single-crossing.md)
- [Strict ex post incentive compatibility and the contraction property](strict-ex-post-incentive-compatibility-and-the-contraction-property.md)

## Proof depends on

- [The contraction property holds exactly when the interdependence matrix has spectral radius below one](the-contraction-property-holds-exactly-when-the-interdependence-matrix-has-spectral-radius-below-one.md)

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Implementation in Direct Mechanisms", Review of Economic Studies 76(4) (2009), 1175–1204, doi:10.1111/j.1467-937X.2009.00553.x, Section 6, the symmetric, common interest and cyclic cases (pp. 1192–1193).
