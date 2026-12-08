# Asymptotic equilibrium with price-independent generalized linear preferences

In the [growth economy with price-independent generalized linear preferences](growth-economy-with-pigl-preferences.md), with $0 < \varepsilon \le \gamma < 1$, suppose the conditions of [existence and uniqueness of the equilibrium path with price-independent generalized linear preferences](existence-and-uniqueness-of-the-equilibrium-path-with-pigl-preferences.md) hold, the last of them strictly:

$$\gamma(g_S - g_G) - \varepsilon\frac{g_S + (1-\alpha)(A - \delta - \rho)}{1 - (1-\alpha)\varepsilon} < 0 .$$

For household $i$ write $\eta^i_G = \nu(P_S/e_i)^\varepsilon(P_G/P_S)^\gamma$ for its goods share and $\sigma_i$ for its elasticity of substitution between goods and services, as on the
[expenditure system of price-independent generalized linear preferences](expenditure-system-of-pigl-preferences.md). Then, along the unique dynamic competitive equilibrium path, as $t \to \infty$:

1. the aggregate goods share $\eta_G(t)$ and every household's goods share $\eta^i_G(t)$ tend to $0$;
2. the expenditure elasticity of goods demand is $1 - \varepsilon$ at every date, and that of services demand tends to $1$ for every household;
3. $\sigma_i(t) \to 1 - \gamma$ for every household $i$.

*Proof.*

- *Part 1.* By parts 1–2 of the existence-and-uniqueness page, substituting $g^*_E - n$ into $g^*_{\eta_G}$ gives the left-hand side of the strict condition, so $g^*_{\eta_G} < 0$ and $\eta_G(t) = \eta_G(0)e^{g^*_{\eta_G}t} \to 0$. Each ratio $e_iN/E$ is constant in $t$, as shown in
    part 2 of the aggregation page, and $\eta^i_G = \eta_G\,(e_iN/E)^{-\varepsilon}/\phi$ with $\phi$ constant, so $\eta^i_G(t) \to 0$ as well.
- *Part 2.* By part 2 of the expenditure-system page, the elasticity for goods is $1 - \varepsilon$ and that for services is $1 + \varepsilon\eta^i_G/(1 - \eta^i_G)$, which tends to $1$ by part 1.
- *Part 3.* By part 3 of that page,

    $$\sigma_i = 1 - \gamma - (\gamma - \varepsilon)\frac{\eta^i_G}{1 - \eta^i_G},$$

    which tends to $1 - \gamma$ by part 1. $\square$

The source states this as its Proposition 3, about the asymptotic equilibrium toward which its unique dynamic competitive equilibrium converges; the
existence and uniqueness of that equilibrium (its Proposition 2) is on the existence-and-uniqueness page. The proof above follows the source's.

## Depends on

- [Aggregation and balanced growth with price-independent generalized linear preferences](aggregation-and-balanced-growth-with-pigl-preferences.md)
- [Expenditure system of price-independent generalized linear preferences](expenditure-system-of-pigl-preferences.md)
- [Growth economy with price-independent generalized linear preferences](growth-economy-with-pigl-preferences.md)
- [Existence and uniqueness of the equilibrium path with price-independent generalized linear preferences](existence-and-uniqueness-of-the-equilibrium-path-with-pigl-preferences.md)

## Proof depends on

None.

## Sources

- T. Boppart, "Structural change and the Kaldor facts in a growth model with relative price effects and non-Gorman preferences", *Econometrica* 82(6):2167–2196, 2014, <https://doi.org/10.3982/ECTA11354>, Section 3.5.4, Definition 2 and Proposition 3 with its proof (printed pp.2186–2187).
