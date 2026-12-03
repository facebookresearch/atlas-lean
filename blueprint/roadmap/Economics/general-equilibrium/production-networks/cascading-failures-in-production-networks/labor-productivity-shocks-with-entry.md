# Labor productivity shocks with entry

Under the hypotheses of [equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md), with $\Lambda$ the elasticity matrix of sales shares in the masses of firms, $\Psi^d$ the demand-side influence matrix and $g$ the vector of output elasticities to fixed costs:

**Theorem.**

1. The equilibrium response of the masses of firms to a labor productivity shock in industry $k$ is

    $$\frac{d\log M}{dz_k} = (I - \Lambda)^{-1}\Bigl(\mathbf 1\,\frac{d(P_c^{\sigma}C)/dz_k}{P_c^{\sigma}C} + \operatorname{diag}(\tilde\alpha)^{-1}\Psi^d e_k\Bigr).$$

2. With free entry, relative output effects of shocks to labor intensities are

    $$\frac{\partial\log C/\partial\log\alpha_k}{\partial\log C/\partial\log\alpha_j} = \frac{g^{\top}(\operatorname{diag}(\tilde\alpha)^{-1} + I)\Psi^d e_k}{g^{\top}(\operatorname{diag}(\tilde\alpha)^{-1} + I)\Psi^d e_j}.$$

## Depends on

- [Equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md)

## Proof depends on

- [Equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md)

## Proof sketch

A proof must differentiate the free-entry conditions in $z_k$. Unlike a fixed-cost shock, a productivity shock moves the consumer centralities directly, through $\partial\tilde\alpha/\partial z_k$, which gives the term $\operatorname{diag}(\tilde\alpha)^{-1}\Psi^d e_k$. It must then chain through the price index as in [equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md), and state how a shock to $\alpha_k$ and a shock to $z_k$ relate.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Appendix D (labor productivity shocks and the extensive margin), Propositions D.1 and D.2. Locators are to the working-paper version, whose numbering differs from the published article. Pages 53–55.
