# Trade cost shocks as productivity shocks

Consider an open economy whose production side is a [nested-CES economy in standard form](nested-ces-economy-in-standard-form.md) with a single domestic factor, whose price is normalized to one. Let $C$ be the set of domestic producers, $\lambda_{ic}$ the share of domestic inputs in the costs of producer $i \in C$, and $b^c_i$ the domestic final expenditure shares.

- The *associated closed economy* has the same producers $C$ and the same elasticities, with input-output matrix $\Omega^c_{ij} = \Omega_{ij}/\sum_{k \in C}\Omega_{ik}$ for $i, j \in C$, and Leontief inverse $\Psi^c = (I - \Omega^c)^{-1}$.
- Its sales shares are $\lambda^c_j = \sum_{i \in C} b^c_i \Psi^c_{ij}$.

**Theorem.** In response to a change in iceberg trade costs, domestic real income changes, to first order, by

$$d \log Y^c = -\sum_{j \in C} \lambda^c_j\, \frac{d \log \lambda_{jc}}{\theta_j - 1}.$$

This is the first-order effect, in the associated closed economy, of the productivity shocks $d \log A_j = -d \log \lambda_{jc}/(\theta_j - 1)$. The equivalence also holds globally for the integrated shocks $A_j = (\lambda_{jc}/\bar\lambda_{jc})^{1/(1 - \theta_j)}$.

In particular, with a single sector and no intermediate inputs, $\lambda^c = 1$ and $Y^c/\bar Y^c = (\lambda_c/\bar\lambda_c)^{1/(1-\theta)}$.

## Depends on

- [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md)

## Proof depends on

- [Hulten's theorem](hulten-s-theorem.md)

## Proof sketch

A proof must:

- derive the domestic price system

    $$d \log p_i = \sum_{j \in C} \Omega^c_{ij}\, d \log p_j + d \log \lambda_{ic}/(\theta_i - 1)$$

    from the CES import demand of each producer;

- solve it with $\Psi^c$, and aggregate with $d \log Y^c = -\sum_i b^c_i\, d \log p_i$;
- for the global statement, show that the CES price index of each producer, restricted to its domestic inputs, scales as $\lambda_{ic}^{1/(\theta_i - 1)}$, so that the open-economy equilibrium prices of domestic goods coincide with those of the closed economy under the integrated shocks;
- state the open-economy assumptions this uses: balanced trade and the treatment of foreign prices as given.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Appendix E (gains from trade in open economies), equation (41) and the single-sector case, after Arkolakis, Costinot and Rodríguez-Clare (2012) and Feenstra (1994). Locators are to NBER Working Paper 23145, revised September 2018, pp. 71–73.
