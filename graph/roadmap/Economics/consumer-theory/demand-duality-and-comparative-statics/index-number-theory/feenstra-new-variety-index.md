# Feenstra exact CES index with new goods

When the set of available varieties changes, the exact CES cost-of-living index equals the Sato–Vartia index over continuing varieties times a correction built from the expenditure share of those continuing varieties. Entry of new varieties lowers the exact index when prices, tastes and the other varieties stay the same.

**Setting.** Let $\sigma>1$. In period $t\in\{0,1\}$ varieties $i\in I_t$ (finite) are available at prices $p_{it}>0$, and unit cost is $c_t=(\sum_{i\in I_t}b_{it}p_{it}^{1-\sigma})^{1/(1-\sigma)}$ with $b_{it}>0$. Let $I\subseteq I_0\cap I_1$ be nonempty with $b_{i0}=b_{i1}$ for $i\in I$. Quantities $q_{it}>0$ are cost-minimizing at $p_t$, and

$$
\lambda_t=\frac{\sum_{i\in I}p_{it}q_{it}}{\sum_{i\in I_t}p_{it}q_{it}}\in(0,1].
$$

**Theorem (Feenstra 1994).** With $P_{SV}(I)$ the Sato–Vartia price index computed over $I$ with shares normalized within $I$,

$$
\frac{c_1}{c_0}=P_{SV}(I)\Big(\frac{\lambda_1}{\lambda_0}\Big)^{1/(\sigma-1)}.
$$

**Proof idea.** CES demand gives $\lambda_t=(c_t(I)/c_t)^{1-\sigma}$, where $c_t(I)$ is the unit cost restricted to $I$, so $c_t=c_t(I)\lambda_t^{1/(\sigma-1)}$. Over the fixed set $I$ with fixed taste weights, the Sato–Vartia index is exact for CES, giving $c_1(I)/c_0(I)=P_{SV}(I)$.

## Depends on

- [Bilateral index number formulas](bilateral-index-formulas.md)
- [Economic price and quantity indexes](economic-price-quantity-index.md)

## Proof depends on

None.

## Sources

- Feenstra (1994), New product varieties and the measurement of international prices, American Economic Review 84, 157–177.
- [Related record: Accounting for Growth with New Inputs, International Economic Review 35 (1994), 429 (a related paper on new inputs, not the price-index paper)](https://doi.org/10.2307/2527062)
- [Diewert (1976), Exact and superlative index numbers, Journal of Econometrics 4, 115–145 (exactness framework)](https://doi.org/10.1016/0304-4076(76)90009-9)
