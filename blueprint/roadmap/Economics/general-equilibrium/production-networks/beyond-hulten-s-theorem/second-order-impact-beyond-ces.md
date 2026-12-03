# Second-order impact beyond CES

**Theorem.** The second-order formulas of [second-order network centrality](second-order-network-centrality.md) and [its multiple-factor version](second-order-network-centrality-with-multiple-factors.md) hold for economies with arbitrary constant-returns production functions, with every term $(\theta_k - 1)\operatorname{Cov}_{\Omega^{(k)}}(u, v)$ replaced by the [input-output substitution operator](input-output-substitution-operator.md) $\Phi_k(u, v)$. In particular, with a single factor,

$$\frac{\partial^2 \log Y}{\partial \log A_j\, \partial \log A_i} = \sum_{k=0}^N \Phi_k\bigl(\Psi_{(i)}, \Psi_{(j)}\bigr).$$

## Depends on

- [Input-output substitution operator](input-output-substitution-operator.md)
- [Second-order network centrality with multiple factors](second-order-network-centrality-with-multiple-factors.md)

## Proof depends on

- [Second-order network centrality](second-order-network-centrality.md)

## Proof sketch

A proof must:

- prove the equality of the two expressions for $\Phi_k$, and its reduction to the covariance in the CES case. Both use the homogeneity of degree zero of $\partial_x C_k$, which gives $\sum_y \Omega_{ky}\,\theta_k(x, y) = 0$, and the treatment of the diagonal terms $x = y$, which the defining sum omits;
- redo the log-linearization of [second-order network centrality](second-order-network-centrality.md) with general cost functions, where the response of input shares is given by the Allen–Uzawa elasticities.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 5 (beyond CES), the generalization following equation (19). Locators are to NBER Working Paper 23145, revised September 2018, pp. 35–37.
