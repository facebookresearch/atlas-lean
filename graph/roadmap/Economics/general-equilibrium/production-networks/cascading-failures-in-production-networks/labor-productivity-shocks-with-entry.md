# Labor productivity shocks with entry

Under the hypotheses of [equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md), with $\Lambda$ the elasticity matrix of sales shares in the masses of firms, $\Psi^d$ the demand-side influence matrix and $g$ the vector of output elasticities to fixed costs:

**Theorem.**

1. The equilibrium response of the masses of firms to a labor productivity shock in industry $k$, at $z = \mathbf 1$, is

$$\frac{d\log M}{d\log z_k} = (I - \Lambda)^{-1}\Bigl((\sigma - 1)\operatorname{diag}(\tilde\alpha)^{-1}\Psi^d\alpha_k e_k - (\sigma - 1)\,\mathbf 1\,\frac{d\log C}{d\log z_k}\Bigr)$$

2. With free entry, relative output effects of shocks to labor intensities are

$$\frac{\partial\log C/\partial\log\alpha_k}{\partial\log C/\partial\log\alpha_j} = \frac{\bigl(\beta^{\top}\Psi_2(I - \Lambda)^{-1}\operatorname{diag}(\tilde\alpha)^{-1} + \beta^{\top}\bigr)\Psi^d\alpha_k e_k}{\bigl(\beta^{\top}\Psi_2(I - \Lambda)^{-1}\operatorname{diag}(\tilde\alpha)^{-1} + \beta^{\top}\bigr)\Psi^d\alpha_j e_j}$$

## Depends on

- [Equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md)

## Proof depends on

- [Equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md)

## Proof sketch

A proof must differentiate the free-entry conditions in $z_k$. Unlike a fixed-cost shock, a productivity shock moves the consumer centralities directly, through $\partial\tilde\alpha/\partial z_k$, which gives the term $\operatorname{diag}(\tilde\alpha)^{-1}\Psi^d e_k$. It must then chain through the price index as in [equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md), and state how a shock to $\alpha_k$ and a shock to $z_k$ relate.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Appendix D (labor productivity shocks and the extensive margin), Propositions D.1 and D.2. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Pages 53–55. Also the published Supplementary Material, proof of Proposition 2, equation (26).
