# Leinster-Meckes maximum diversity theorem

For similarity-sensitive diversity indices of all orders, a single species distribution maximizes every order simultaneously, and the maximum value is the same for every order.

Let $Z$ be an $n \times n$ symmetric matrix with entries in $[0, 1]$ and $Z_{ii} = 1$ (species similarities). For a probability vector $p$ and $q \in [0, \infty]$ define $D_q^Z(p) = \bigl(\sum_{i : p_i > 0}p_i(Zp)_i^{q - 1}\bigr)^{1/(1 - q)}$ for $q \ne 1, \infty$, $D_1^Z(p) = \exp\bigl(-\sum_{i : p_i > 0}p_i\ln(Zp)_i\bigr)$ and $D_\infty^Z(p) = 1/\max_{i : p_i > 0}(Zp)_i$.

**Theorem (Leinster and Meckes, 2016).** There is a probability vector $p^*$ that maximizes $D_q^Z$ for all $q \in [0, \infty]$ simultaneously, and the maximum value $D_{\max}(Z)$ does not depend on $q$:

$$
D_q^Z(p^*) = \sup_p D_q^Z(p) = D_{\max}(Z) \quad \text{for all } q \in [0, \infty].
$$

Moreover $D_{\max}(Z) = \max_B \sum_{i \in B}w_i^B$, the maximum over subsets $B$ of species for which $Z_{BB}$ has a weighting $w^B \ge 0$ with $Z_{BB}w^B = \mathbf{1}$; this value is the magnitude of the maximizing subsystem, so maximizing distributions can be found by finitely many linear-algebra computations.

## Depends on

None.

## Proof depends on

- [Gibbs variational principle](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/is-greatest-integral-sub-kl-div.md)
- [Brouwer's fixed-point theorem](../../../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-of-finite.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Similarity-sensitive diversity of order q and its monotonicity in q.
2. Weightings, magnitude and the order-independence of the maximum.
3. Existence of a simultaneous maximizer and the finite computational characterization.

## Sources

- [T. Leinster and M. W. Meckes, *Maximizing diversity in biology and beyond*, Entropy 18 (2016), 88](https://doi.org/10.3390/e18030088)
- [T. Leinster and C. A. Cobbold, *Measuring diversity: the importance of species similarity*, Ecology 93 (2012), 477-489](https://doi.org/10.1890/10-2402.1)
