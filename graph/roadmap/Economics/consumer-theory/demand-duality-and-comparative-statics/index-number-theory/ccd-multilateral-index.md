# CCD multilateral transitive superlative index

The Caves–Christensen–Diewert multilateral Törnqvist index compares every unit with a geometric-mean reference unit. It is transitive by construction, reduces to the bilateral Törnqvist index for two units, and is exact for a common linearly homogeneous translog aggregator.

**Setting.** Consider units $k=1,\dots,K$ with $K\ge 2$, prices $p^k\in\mathbb{R}^N_{++}$, quantities $q^k\in\mathbb{R}^N_{++}$ and shares $s^k$. Let $\bar s_n=\frac1K\sum_k s_n^k$ and $\overline{\ln q_n}=\frac1K\sum_k\ln q_n^k$. Define $A_k=\sum_n\frac12(s_n^k+\bar s_n)(\ln q_n^k-\overline{\ln q_n})$ and the index of unit $k$ relative to unit $l$ by $\ln Q_{k/l}=A_k-A_l$.

**Theorem (Caves, Christensen and Diewert 1982).** 

1. Transitivity: $Q_{k/l}\,Q_{l/m}=Q_{k/m}$ for all $k,l,m$.
2. For $K=2$, $Q_{1/2}$ is the bilateral Törnqvist quantity index.
3. If $f$ is a linearly homogeneous translog aggregator and each $q^k$ maximizes $f$ over $\{q\in\mathbb{R}^N_{++}: p^k\cdot q\le p^k\cdot q^k\}$, then

    $$
    Q_{k/l}=\frac{f(q^k)}{f(q^l)} .
    $$

**Proof idea.** Transitivity is immediate from the difference form. For exactness, optimality gives $s^k=\nabla\ln f$ at $\ln q^k$; since this gradient is affine in $\ln q$, its value at $\overline{\ln q}$ is $\bar s$, and the quadratic identity gives $A_k=\ln f(q^k)-\ln f(\bar q)$ with $\ln\bar q=\overline{\ln q}$.

## Depends on

- [Bilateral index number formulas](bilateral-index-formulas.md)
- [Economic price and quantity indexes](economic-price-quantity-index.md)

## Proof depends on

- [Tornqvist index is exact for translog](diewert-tornqvist-exact-translog.md)

## Sources

- [Caves, Christensen and Diewert (1982), Multilateral Comparisons of Output, Input, and Productivity Using Superlative Index Numbers, The Economic Journal 92, 73–86](https://doi.org/10.2307/2232257)
