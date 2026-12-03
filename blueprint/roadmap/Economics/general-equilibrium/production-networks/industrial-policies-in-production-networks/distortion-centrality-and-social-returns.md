# Distortion centrality and social returns

In a [distorted equilibrium](distorted-equilibrium.md) with every $Q_i > 0$, perturb sector $i$'s cost minimization by a subsidy $\tau_{ik}$ on input $k$: the producer faces $(1 + \chi_{ik})P_k/(1 + \tau_{ik})$ for good $k$, and all other conditions of the equilibrium are unchanged.

- *(Outside financing.)* The subsidy's cost $P_kM_{ik}\tau_{ik}/(1 + \tau_{ik})$ is financed from outside the economy. The *social marginal return* is

    $$SR_{ik} = \frac{dC/d\tau_{ik}}{d\bigl(P_kM_{ik}\tau_{ik}/(1 + \tau_{ik})\bigr)/d\tau_{ik}}\Bigm|_{\tau_{ik} = 0}.$$

- *(Public expenditure.)* Alternatively, a government spends $E$ financed by a lump-sum tax $T$, consumers consume $C = WL - T$, and the final good clears as $C + E = Y - {}$(the non-rebated distortion payments). The subsidy is financed by cutting $E = T - P_kM_{ik}\tau_{ik}/(1 + \tau_{ik})$ with $T$ fixed, and $SR_{ik} = -\dfrac{dC/d\tau_{ik}}{dE/d\tau_{ik}}\Bigm|_{\tau_{ik} = 0}$.

Suppose the perturbed equilibrium is differentiable in $\tau_{ik}$ at $0$, and $M_{ik} > 0$.

**Theorem.** In both settings, $SR_{ik} = PR_{ik}\cdot\xi_i$. More generally, for a common subsidy $\tau_i$ on a set $\Theta_i$ of inputs,

$$SR_i = \xi_i\sum_{k \in \Theta_i}\sigma_{ik}/\sum_{k \in \Theta_i}\omega_{ik}.$$

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

- [Influence and sectoral shocks in a distorted equilibrium](influence-and-sectoral-shocks-in-a-distorted-equilibrium.md)
- [Production elasticities in a distorted equilibrium](production-elasticities-in-a-distorted-equilibrium.md)

## Proof sketch

A proof must:

- note that the subsidy enters sector $i$'s unit cost exactly like a fall in $\ln(1 + \chi_{ik})$. So by [influence and sectoral shocks in a distorted equilibrium](influence-and-sectoral-shocks-in-a-distorted-equilibrium.md), $d\ln C/d\tau_{ik} = \mu_i\sigma_{ik}$ at $\tau_{ik} = 0$;
- compute the marginal cost $P_kM_{ik}$ at $\tau_{ik} = 0$, and write

    $$C\mu_i\sigma_{ik}/(P_kM_{ik}) = \mu_i\sigma_{ik}/(\gamma_i\omega_{ik}) = \xi_i\,PR_{ik},$$

    using $C = WL$ and [production elasticities in a distorted equilibrium](production-elasticities-in-a-distorted-equilibrium.md);

- for public expenditure, show that the lump-sum tax leaves the price system unchanged, so the same derivative applies;
- for a set of inputs, sum over $k \in \Theta_i$.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section 4.1, Definitions 4–5 and Theorem 1; Section 4.2, Definitions 6–7, Theorem 2 and Corollary 1; proofs in Appendices A.4–A.5. Locators are to the working paper draft of October 2017, whose text was read; the published numbering was not checked. Pages 18–23 and 56–58.
