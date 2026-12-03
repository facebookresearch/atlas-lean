# Microfoundations of distorted equilibria

Each of the following decentralized economies has equilibrium prices and allocations that form a [distorted equilibrium](distorted-equilibrium.md) with the stated distortions.

1. *(Working capital with free entry.)* Firms pay fixed cost $\kappa_i$ to enter sector $i$ and must finance the inputs $j \in D_i$ from working capital $\Gamma_i$ per firm: $\chi_{ij} = \kappa_i/\Gamma_i$ for $j \in D_i$, and $0$ otherwise.
2. *(Monitoring costs.)* A competitive lender finances the inputs in $D_i$ at a proportional cost $\chi$ in final goods: $\chi_{ij} = \chi$ for $j \in D_i$, and $0$ otherwise.
3. *(Monopolistic competition with free entry.)* Varieties combine through a CES aggregator with elasticity $\sigma_i > 1$, normalized to remove love of variety: $\chi_{ij} = \chi^L_i = 1/(\sigma_i - 1)$.
4. *(Marshallian externalities with free entry.)* Firms produce $q_i = z_i(Q_i/N_i)^{1-\alpha_i}F_i(\ell_i, m_i)^{\alpha_i}$, $\alpha_i \in (0, 1)$, taking average output $Q_i/N_i$ as given. Sectoral output is then $z_i^{1/\alpha_i}F_i(L_i, M_i)$, and the first-order conditions give $\chi_{ij} = \chi^L_i = (1 - \alpha_i)/\alpha_i$.

In each case the distortion payments (entry costs, monitoring costs) are paid in final goods and are not rebated.

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

None.

## Proof sketch

For each microfoundation, a proof must:

- write the firm's problem;
- derive its first-order conditions, which multiply the prices of the affected inputs by $1 + \chi$;
- pin down $\chi$ by the free-entry or zero-profit condition;
- aggregate by constant returns;
- check the final-good accounting of condition 4.

In case 1 the Lagrange multiplier on the constraint equals $\kappa_i/\Gamma_i$ because variable profit $\chi_i\Gamma_i$ equals the entry cost. The labor wedge in cases 1–2 is zero.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section 2.2, the four microfoundations of the distorted equilibrium. Locators are to the working paper draft of October 2017, whose text was read; the published numbering was not checked. Pages 9–13.
