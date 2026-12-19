# Equality of plasma and interstitial-fluid AUC under passive exchange

Let $C_P(t)$ be the free drug concentration in plasma and $C_{ISF}(t)$ the free concentration at a site in the interstitial fluid (ISF). Assume that the drug is not eliminated locally in the tissue, that plasma and ISF are the only relevant compartments, and that exchange is passive with a constant rate constant $k_D > 0$. Precisely: $C_P(t) \ge 0$ for $t \ge 0$ and $C_P$ is integrable on $(0, \infty)$, so that

$$AUC_{plasma} = \int_0^\infty C_P(t)\,dt$$

is finite; and $C_{ISF}$ is continuous for $t \ge 0$, starts drug-free, and satisfies

$$\frac{dC_{ISF}}{dt} = k_D\,\big(C_P(t) - C_{ISF}(t)\big), \qquad C_{ISF}(0) = 0,$$

at every $t > 0$ outside a countable set of times, at which $C_P$ may jump (as at the times of intravenous bolus doses). Then:

1. for $t \ge 0$, $C_{ISF}(t) = \int_0^t e^{-k_D(t-s)}\,k_D\,C_P(s)\,ds$, the [effect-compartment concentration](../pharmacodynamic-response-models/effect-conc.md) with initial value $0$: the convolution of $C_P$ with the kernel $k_D e^{-k_D t}$;
2. $C_{ISF}(t) \ge 0$ for $t \ge 0$;
3. for $T \ge 0$, $\int_0^T C_{ISF}(t)\,dt = \int_0^T C_P(t)\,dt - C_{ISF}(T)/k_D$: the exposure in the interstitial fluid trails the plasma exposure by $C_{ISF}(T)/k_D$;
4. $C_{ISF}$ is integrable on $(0, \infty)$, and

    $$AUC_{ISF} = \int_0^\infty C_{ISF}(t)\,dt = AUC_{plasma},$$

    a total that does not depend on $k_D$.

## Sources

- M. K. Erdal, T. E. Kippin, J. P. Hespanha, K. W. Plaxco, Methods of estimating plasma pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial fluid drug concentrations, Clin. Transl. Sci. 18 (2025), e70248, Theorem 1 and Eq. (1). <https://doi.org/10.1111/cts.70248> (PMCID: PMC12224287)
