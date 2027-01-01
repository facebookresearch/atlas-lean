# Identifiability of the plasma concentration profile from two interstitial-fluid sites

Let $C_P(t)$ be the plasma drug concentration and let $C_1(t)$, $C_2(t)$ be the concentrations at two sites in the interstitial fluid, each exchanging passively with plasma:

$$\frac{dC_1}{dt} = k_1\,\big(C_P(t) - C_1(t)\big), \qquad \frac{dC_2}{dt} = k_2\,\big(C_P(t) - C_2(t)\big), \qquad k_1, k_2 > 0,$$

for $t > 0$, with $C_1 = C_2 = C_P = 0$ before $t = 0$, $C_1$ and $C_2$ continuous, and $C_P$ continuous on $[0, \infty)$. The parameters (the rate constants and the whole profile $C_P$) are called uniquely identifiable from an output $y$ if any two non-identical sets of parameter values give distinct outputs.

1. With a single site, $k_1$ and $C_P$ are not uniquely identifiable from $C_1$ alone (and likewise for $k_2$ and $C_P$ from $C_2$).
2. With both sites, $k_1$, $k_2$ and $C_P$ are uniquely identifiable from the ordered pair of observed profiles $(C_1, C_2)$ among parameter values with $k_1 \ne k_2$ that produce two different ISF concentration–time profiles, $C_1 \not\equiv C_2$: two such parameter sets that give the same pair coincide.

## Related topics

- [Plasma identifiability for right-derivative site solutions](plasma-identifiability-two-site.md)

## Sources

- M. K. Erdal, T. E. Kippin, J. P. Hespanha, K. W. Plaxco, Methods of estimating plasma pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial fluid drug concentrations, Clin. Transl. Sci. 18 (2025), e70248, Definition 2, Theorem 2 and Eq. (2). <https://doi.org/10.1111/cts.70248> (PMCID: PMC12224287)
