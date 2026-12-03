# Influence and sectoral shocks in a distorted equilibrium

In a [distorted equilibrium](distorted-equilibrium.md) with every $Q_i > 0$, suppose the equilibrium is locally unique and differentiable in the productivities $z$ and the distortions $\chi$. Write $P = (P_1, \dots, P_S)$ and $\sigma^L = (\sigma^L_1, \dots, \sigma^L_S)$.

**Theorem.**

1. *(Productivity.)*

    $$\dfrac{d\ln P}{d\ln z_i} = (I - \Sigma)^{-1}\Bigl(\dfrac{d\ln W}{d\ln z_i}\,\sigma^L - e_i\Bigr),$$

    and $\dfrac{d\ln W}{d\ln z_i} = \dfrac{d\ln C}{d\ln z_i} = \mu_i$.

2. *(Distortions.)*

    $$\dfrac{d\ln P}{d\ln(1 + \chi_{ij})} = (I - \Sigma)^{-1}\Bigl(\dfrac{d\ln W}{d\ln(1 + \chi_{ij})}\,\sigma^L + \sigma_{ij}\,e_i\Bigr),$$

    and

    $$\dfrac{d\ln W}{d\ln(1 + \chi_{ij})} = \dfrac{d\ln C}{d\ln(1 + \chi_{ij})} = -\mu_i\,\sigma_{ij}.$$

Without distortions $\Sigma = \Omega$ and $\mu = \gamma$, so part 1 contains Hulten's theorem for consumption.

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

- [Production elasticities in a distorted equilibrium](production-elasticities-in-a-distorted-equilibrium.md)
- [Shephard's lemma](../../../consumer-theory/shephard-s-lemma/has-fderiv-at-expenditure-eq-of-is-hicks.md)

## Proof sketch

A proof must:

- differentiate the price system $\ln P_i = \ln\mathcal C_i(W, P)$, using $\partial\ln\mathcal C_i/\partial\ln P_j = \sigma_{ij}$ and $\partial\ln\mathcal C_i/\partial\ln W = \sigma^L_i$ from [production elasticities in a distorted equilibrium](production-elasticities-in-a-distorted-equilibrium.md), together with $\partial\ln\mathcal C_i/\partial\ln z_i = -1$ and $\partial\ln\mathcal C_i/\partial\ln(1 + \chi_{ij}) = \sigma_{ij}$, both by the envelope argument behind [Shephard's lemma](../../../consumer-theory/shephard-s-lemma/has-fderiv-at-expenditure-eq-of-is-hicks.md);
- differentiate the normalization $\mathcal C^F(P) = 1$, whose log-gradient is $\beta$, to solve for $d\ln W$;
- use $C = WL$ with $L$ fixed.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section 3, Proposition 1 and Lemma 3, with proofs in Appendices A.2–A.3. Locators are to the working paper draft of October 2017, whose text was read; the published numbering was not checked. Pages 15–16 and 54–55.
