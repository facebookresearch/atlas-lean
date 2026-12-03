# Working capital and sales subsidies

Consider a [distorted equilibrium](distorted-equilibrium.md) with every $Q_i > 0$, with public expenditure as in [distortion centrality and social returns](distortion-centrality-and-social-returns.md).

- *(Working capital.)* The distortions come from working-capital constraints with free entry: a measure $N_i$ of firms enters sector $i$ at fixed cost $\kappa_i$, and each firm must finance its purchases of the inputs $j \in D_i$ from working capital $\Gamma_i$. Then $\chi_{ij} = \chi_i = \kappa_i/\Gamma_i$ for $j \in D_i$ and $\chi_{ij} = 0$ otherwise. A transfer $\eta_i$ to each firm, financed by $E = T - \eta_iN_i$, has private value $PR^K_i = \partial\pi_i/\partial\eta_i|_{\eta_i = 0} = 1 + \chi_i$ and social value $SR^K_i = -\dfrac{dC/d\eta_i}{dE/d\eta_i}\Bigm|_{\eta_i = 0}$.
- *(Sales subsidy.)* A subsidy $\tau_i$ per dollar of sector $i$'s revenue, financed by $E$, has social marginal return

    $$SR^{\text{Sales}}_i = -\dfrac{dC/d\tau_i}{dE/d\tau_i}\Bigm|_{\tau_i = 0}.$$

Suppose the perturbed equilibria are differentiable at zero.

**Theorem.** $SR^K_i = PR^K_i\cdot\xi_i$ and $SR^{\text{Sales}}_i = \xi_i$.

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)
- [Distortion centrality and social returns](distortion-centrality-and-social-returns.md)

## Proof depends on

- [Distortion centrality and social returns](distortion-centrality-and-social-returns.md)

## Proof sketch

A proof must:

- for working capital, show that a marginal transfer relaxes the constraint on the inputs in $D_i$ like a common subsidy on that set. Then apply the set version of [distortion centrality and social returns](distortion-centrality-and-social-returns.md), with private return $\sum_{k \in D_i}\sigma_{ik}/\sum_{k \in D_i}\omega_{ik} = 1 + \chi_i$;
- for the sales subsidy, show that it scales all of sector $i$'s first-order conditions by $1 + \tau_i$, like a subsidy on every input at once, and that the resulting private return is one.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section 2.2, the working-capital microfoundation; Section 4.3, Proposition 2; Section 4.4, Proposition 3; proofs in Appendices A.6–A.7. Locators are to the working paper draft of October 2017, whose text was read; the published numbering was not checked. Pages 9–10, 23–26 and 58–59.
