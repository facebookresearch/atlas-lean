# Network origins of aggregate fluctuations

A Cobb–Douglas input–output economy has a finite set of $n$ sectors, a labor share $\alpha \in (0,1)$, an input–output matrix $W$ with nonnegative entries and every row sum equal to one, distributions $F_i$ of the log sectoral productivity shocks $\varepsilon_i$ with shocks $z_i = e^{\varepsilon_i}$, a constant $A > 0$, a household that supplies one unit of labor and has utility $A \prod_i c_i^{1/n}$, and competitive sectors with technologies $x_i = z_i^{\alpha} \ell_i^{\alpha} \prod_j x_{ij}^{(1-\alpha) w_{ij}}$.

## Idea

The classical diversification argument says that independent shocks to $n$ sectors should average out as $n$ grows. Acemoglu, Carvalho, Ozdaglar and Tahbaz-Salehi study how input–output linkages, summarized by the influence vector defined here, affect this; aggregate output is the influence-weighted sum of the sectoral shocks, so aggregate volatility is governed by the Euclidean norm of the influence vector. A dominant supplier keeps that norm bounded away from zero, asymmetric degrees and common suppliers of high-degree sectors slow its decay, and balanced networks diversify at the usual rate. Most of these results are planned statements whose proofs are still to be broken down.

## Statements

- [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy.md)
- [Joint law of the shocks of the Cobb–Douglas input–output economy](shock-law.md)
- [Competitive equilibrium of the Cobb–Douglas input–output economy](is-competitive-equilibrium.md)
- [Degree of a sector](degree.md)
- [Average degree](average-degree.md)
- [Coefficient of variation of the degrees](coefficient-of-variation.md)
- [Influence vector](influence-vector.md)
- [The Leontief inverse in the influence vector exists](is-unit-one-sub-smul-transpose.md)
- [Aggregate output is an influence-weighted sum of sectoral shocks](aggregate-output-is-influence-weighted-sum-of-sectoral-shocks.md)
- [Degree asymmetry bounds aggregate volatility from below](degree-asymmetry-bounds-aggregate-volatility-from-below.md)
- [Star network economy](star-network-economy.md)
- [Power-law degree sequence](power-law-degree-sequence.md)
- [Power-law degrees slow the decay of aggregate volatility](power-law-degrees-slow-the-decay-of-aggregate-volatility.md)
- [Second-order interconnectivity coefficient](second-order-interconnectivity-coefficient.md)
- [Second-order interconnections bound aggregate volatility from below](second-order-interconnections-bound-aggregate-volatility-from-below.md)
- [Balanced economies have diversifiable volatility](balanced-economies-have-diversifiable-volatility.md)
- [Variance of a weighted sum of independent shocks](variance-of-a-weighted-sum-of-independent-shocks.md)
- [Two networks with the same degree sequence](two-networks-with-the-same-degree-sequence.md)
- [Higher-order interconnections bound aggregate volatility from below](higher-order-interconnections-bound-aggregate-volatility-from-below.md)

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 2 (the economy (1)–(2), Assumption 1, the degree, equations (3)–(5)), Section 3 (Assumption 2, equation (6), Theorem 1, Definitions 1–4, Theorems 2–4, Corollaries 1–2, Examples 1–2) and Appendix D (Theorem A.4) and Appendices A and C.
