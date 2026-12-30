# Equality of plasma and interstitial-fluid AUC under passive exchange

Let $C_P(t) \ge 0$ be the free drug concentration in plasma and $C_{ISF}(t)$ the free concentration at a site in the interstitial fluid (ISF), $t \ge 0$. Assume that the drug is not eliminated locally in the tissue, that plasma and ISF are the only relevant compartments, and that exchange is passive with a constant rate constant $k_D > 0$:

$$\frac{dC_{ISF}}{dt} = k_D\,\big(C_P(t) - C_{ISF}(t)\big), \qquad C_{ISF}(0) = 0 .$$

Define the areas under the curves

$$AUC_{plasma} = \int_0^\infty C_P(t)\,dt, \qquad AUC_{ISF} = \int_0^\infty C_{ISF}(t)\,dt .$$

If $AUC_{plasma}$ is finite, then $AUC_{ISF} = AUC_{plasma}$. The value of $k_D$ only changes how fast the ISF exposure accumulates, not its total: the ISF profile is a delayed, smoothed copy of the plasma profile with the same integral.

## Sources

- M. K. Erdal, T. E. Kippin, J. P. Hespanha, K. W. Plaxco, Methods of estimating plasma pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial fluid drug concentrations, Clin. Transl. Sci. 18 (2025), e70248, Theorem 1 and Eq. (1). <https://doi.org/10.1111/cts.70248> (PMCID: PMC12224287)
