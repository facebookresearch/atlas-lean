# GDP with Cobb–Douglas industries and entry

In a [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md) with $\sigma = 1$, Dixit–Stiglitz varieties and constant markups, let entry be free, with fixed costs $f$ and productivities $z$, and let $C(z, f)$ be equilibrium real GDP.

**Theorem.**

$$\log C(z, f) = \beta^{\top}(I - \Omega)^{-1}\Bigl(\alpha\circ\log z - \frac{1}{\varepsilon - 1}\circ\log f\Bigr) + \text{const},$$

so the *exit centralities* $\tilde v_k = -\partial\log C/\partial\log f_k$ are

$$\tilde v = \bigl(\beta^{\top}(I - \Omega)^{-1}\bigr)^{\top}\circ\frac{1}{\varepsilon - 1},$$

The equilibrium masses of firms are $M_k = \tilde\beta_k/(f_k\varepsilon_k)$, so that the variety terms are $\tilde M_k = M_k^{1/(\varepsilon_k - 1)} = (\tilde\beta_k/(f_k\varepsilon_k))^{1/(\varepsilon_k - 1)}$.

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

- [Profits in terms of supplier and consumer centrality](profits-in-terms-of-supplier-and-consumer-centrality.md)

## Proof sketch

A proof must:

- note that with $\sigma = 1$, $S = \mu^{-1}$ does not depend on $M$, so $\tilde\beta$ is exogenous;
- use free entry with the profit formula of [profits in terms of supplier and consumer centrality](profits-in-terms-of-supplier-and-consumer-centrality.md), where $P_cC = 1$ under the numeraire normalization, to get $M_k$;
- write the Cobb–Douglas price system in logs, with the variety term $\log\tilde M_k = \frac{1}{\varepsilon_k - 1}\log M_k$, and solve it with $(I - \Omega)^{-1}$;
- aggregate with the household's Cobb–Douglas weights, collecting the constants.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 5.2, Proposition 5.1. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Pages 18–19. Also the published Supplementary Material, Lemma 6.
