# Bialek-Rieke-de Ruyter-Warland reconstruction lower bound on spike-train information rate

The information rate of a spike train about a Gaussian stimulus is bounded below by half the integral of the logarithm of the ratio of stimulus spectrum to reconstruction-error spectrum, for any linear reconstruction; the optimal linear decoder gives the best such bound.

Let $s(t)$ be a stationary zero-mean Gaussian process with power spectrum $S_s(\omega)$, positive on a set $B$ and zero outside, with $\int_B |\log S_s(\omega)|\, d\omega < \infty$. Let $\rho$ be a spike train jointly stationary with $s$, let $s_{\mathrm{est}}$ be obtained from $\rho$ by a time-invariant linear filter, and let $E(\omega)$ be the power spectrum of the error $s - s_{\mathrm{est}}$, assumed positive on $B$ with $\int_B |\log E(\omega)|\, d\omega < \infty$.

**Theorem (Bialek, Rieke, de Ruyter van Steveninck and Warland, 1991).** Under the hypotheses above, the mutual information rate between stimulus and spike train satisfies

$$
R_{\mathrm{info}} \ge \frac{1}{2} \int_B \log_2 \frac{S_s(\omega)}{E(\omega)}\, \frac{d\omega}{2\pi} ,
$$

because information cannot increase from $\rho$ to $s_{\mathrm{est}}$, the conditional entropy rate of $s$ given $s_{\mathrm{est}}$ is at most that of the error, and a Gaussian process maximizes entropy rate at fixed spectrum. For the optimal (Wiener) linear estimate $E \le S_s$, so the integrand is nonnegative; writing $S_s / E = 1 + \mathrm{SNR}$ with the effective noise referred to the stimulus gives the authors' form $\frac{1}{2}\int \log_2(1 + \mathrm{SNR})$. An independent spike train gives the zero estimate, $E = S_s$, and the bound $0$.

## Depends on

None.

## Proof depends on

- [Mutual information of the Gaussian-input linear Gaussian channel](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)
- [Data-processing inequality](../../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-le-right-of-ma.md)
- [Differential entropy and Gaussian maximum entropy](../../../../InformationTheory/channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Data-processing inequality from the spike train to any estimate computed from it.
2. Bound of the conditional entropy rate by the entropy rate of the error and the Gaussian maximum-entropy property at fixed spectrum.
3. Spectral form of the bound, the optimal Wiener filter and the signal-to-noise form.

## Sources

- [W. Bialek, F. Rieke, R. R. de Ruyter van Steveninck and D. Warland, *Reading a neural code*, Science 252 (1991), 1854-1857](https://doi.org/10.1126/science.2063199)
