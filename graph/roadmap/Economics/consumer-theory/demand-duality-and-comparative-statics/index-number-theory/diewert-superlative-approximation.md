# Superlative indexes approximate each other

The Fisher, Törnqvist and quadratic-mean-of-order-r price indexes agree to second order at every point where the two situations have equal prices and equal quantities. Consequently these superlative indexes are numerically close for small changes and approximately consistent in aggregation.

**Setting.** View each bilateral price index as a function $P(p^0,p^1,q^0,q^1)$ on $\mathbb{R}^{4N}_{++}$. Let $P_F$ be the Fisher index, $P_T$ the Törnqvist index and, for $r\ne 0$, $P_r$ the quadratic mean of order $r$ price index (the price analogue of $Q_r$). All are twice continuously differentiable on $\mathbb{R}^{4N}_{++}$.

**Theorem (Diewert 1978).** At every point with $p^0=p^1=p$ and $q^0=q^1=q$ in $\mathbb{R}^N_{++}$, the indexes $P_F$, $P_T$ and $P_r$ ($r\ne 0$) have equal values (namely $1$), equal first-order partial derivatives and equal second-order partial derivatives with respect to all $4N$ arguments. Moreover, for any partition of the goods into groups, the two-stage Fisher (or Törnqvist) index built from group subindexes and group values agrees with the corresponding single-stage index to second order at such points.

## Expansion

- Write each index as $\exp$ of a function of log price ratios and shares and expand to second order around $p^0=p^1$, $q^0=q^1$.
- Show the first-order terms all equal the share-weighted average of $\ln(p_n^1/p_n^0)$ at the common point.
- Compare second-order terms: the symmetric weighting by base and current shares makes the quadratic terms coincide for $P_F$, $P_T$ and $P_r$.
- For aggregation, apply the same expansion to the two-stage index, using that group subindexes and group shares coincide to first order with their single-stage counterparts.

## Depends on

- [Bilateral index number formulas](bilateral-index-formulas.md)
- [Quadratic mean of order r index exactness](diewert-quadratic-mean-order-r.md)
- [Tornqvist index is exact for translog](diewert-tornqvist-exact-translog.md)

## Proof depends on

- [Bilateral index number formulas](bilateral-index-formulas.md)

## Sources

- [Diewert (1978), Superlative Index Numbers and Consistency in Aggregation, Econometrica 46, 883–900](https://doi.org/10.2307/1909755)
