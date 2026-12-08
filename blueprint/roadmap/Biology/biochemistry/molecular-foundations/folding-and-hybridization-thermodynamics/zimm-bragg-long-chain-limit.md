# Zimm–Bragg partition function and its long-chain limit

The Zimm–Bragg partition function has an exact closed form in the transfer-matrix eigenvalues $\lambda_\pm$; as $n \to \infty$ at fixed $\sigma > 0$, $\frac{1}{n}\ln q(n; s, \sigma) \to \ln\lambda_+$ and the fractional helicity converges to $\theta_\infty(s) = s\,\partial_s\ln\lambda_+$, which equals $1/2$ at $s = 1$ with slope $1/(4\sqrt{\sigma})$.

**Setting.** Work in the [Zimm–Bragg model of the helix–coil transition](zimm-bragg-helix-coil-model.md) with parameters $s > 0$ and $\sigma > 0$, transfer matrix $M(s, \sigma)$, and eigenvalues $\lambda_\pm(s, \sigma)$ from the [transfer-matrix identity and eigenvalues](zimm-bragg-transfer-matrix-identity.md).

**Theorem.**

1. *Exact finite-chain partition function.* For every integer $n \ge 1$ and all $s, \sigma > 0$,

    $$
    q(n; s, \sigma) = \frac{\lambda_+^{n+1}(1 - \lambda_-) - \lambda_-^{n+1}(1 - \lambda_+)}{\lambda_+ - \lambda_-}.
    $$

2. *Long-chain free-energy and helicity limits.* For every fixed $\sigma > 0$ and $s > 0$, as $n \to \infty$,

    $$
    \frac{1}{n}\ln q(n; s, \sigma) \longrightarrow \ln \lambda_+,
    $$

    and the fractional helicity $\theta_H(n; s, \sigma)$ converges pointwise to

    $$
    \theta_\infty(s) = s\,\frac{\partial \ln \lambda_+}{\partial s} = \frac{1}{2}\left(1 + \frac{s - 1}{\sqrt{(s - 1)^2 + 4\sigma s}}\right).
    $$

3. *Midpoint and transition slope.* At $s = 1$, $\theta_\infty(1) = 1/2$ and $\theta_\infty'(1) = 1 / (4\sqrt{\sigma})$. If a differentiable function $s(T) > 0$ satisfies the van 't Hoff law $d\ln s / dT = \Delta H_{HC} / (R T^2)$ with $s(T_m) = 1$ at $T_m > 0$ and $\sigma > 0$ constant, then

    $$
    \left|\frac{d\theta_\infty}{dT}\right|_{T=T_m} = \frac{|\Delta H_{HC}|}{4\sqrt{\sigma}\,R T_m^2},
    $$

    and equivalently $|\Delta h_{HC}| / (4\sqrt{\sigma}\,k_B T_m^2)$ with molecular enthalpy $\Delta h_{HC}$.

## Depends on

- [Zimm–Bragg model of the helix–coil transition](zimm-bragg-helix-coil-model.md)
- [Transfer-matrix identity and eigenvalues for the Zimm–Bragg model](zimm-bragg-transfer-matrix-identity.md)

## Proof depends on

- [Transfer-matrix identity and eigenvalues for the Zimm–Bragg model](zimm-bragg-transfer-matrix-identity.md)

## Sources

- A. Badasyan, "System Size Dependence in the Zimm–Bragg Model: Partition Function Limits, Transition Temperature and Interval", *Polymers* 13(12) (2021), 1985, <https://doi.org/10.3390/polym13121985> (PMC8235631): sections "3. Results" and "3.1.1. Infinite Chain Limit", Eqs. (16) and (18) (exact eigenvalue partition function at $N = n + 1$ and infinite-chain limit $Z \sim \lambda_1^N$).
- J. Schreck and J.-M. Yuan, "Statistical Mechanical Treatments of Protein Amyloid Formation", *International Journal of Molecular Sciences* 14(9) (2013), 17420–17452, <https://doi.org/10.3390/ijms140917420> (PMC3794734): section "3.1. Partition Function for Helix-Coil Transitions in Proteins", Eqs. (4)–(5), and section "3.2. Thermodynamic Properties of Proteins", Eqs. (6) and (10) (exact long-chain helicity $\theta = \frac{1}{2} + (s - 1)/(2\sqrt{(s - 1)^2 + 4\sigma s})$).
- J. Seelig and A. Seelig, "Protein Unfolding—Thermodynamic Perspectives and Unfolding Models", *International Journal of Molecular Sciences* 24(6) (2023), 5457, <https://doi.org/10.3390/ijms24065457> (PMC10049513): section "2.2.2. Statistical-Mechanical Models", part (c), Eq. (29) (open-boundary Zimm–Bragg partition function).
- A. Tokmakoff, *Concepts in Biophysical Chemistry* (graduate lecture notes, page modified 2025-02-11), Section 18.1 "Helix–Coil Transition" (<https://chem.libretexts.org/Bookshelves/Biological_Chemistry/Concepts_in_Biophysical_Chemistry_%28Tokmakoff%29/05:_Cooperativity/18:_Cooperativity/18.01:_HelixCoil_Transition>): subsections "Multiple stretches" (long-chain helicity, $\theta_\infty(1) = 1/2$, $(d\theta/ds)_{s=1} = 1/(4\sigma^{1/2})$) and "Temperature Dependence" (van 't Hoff relation for $s(T)$ and melting-curve slope at $T_m$).
