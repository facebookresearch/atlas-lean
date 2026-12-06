# Bounds and asymptotic airborne fraction under multi-reservoir impulse response

Under a linear multi-reservoir carbon-cycle impulse response, the cumulative airborne fraction is the ratio of the atmospheric carbon anomaly to cumulative emissions.

Let $G(t) = a_0 + \sum_{i=1}^m a_i e^{-t/\tau_i}$ be a [multi-reservoir carbon impulse response function](multi-reservoir-carbon-impulse-response.md) ($a_0 \ge 0$, $a_i, \tau_i > 0$, $a_0 + \sum_{i=1}^m a_i = 1$). For any continuous nonnegative emission trajectory $E : [0, \infty) \to [0, \infty)$ with positive cumulative emissions $I(T) = \int_0^T E(s)\,ds > 0$, define the **cumulative airborne fraction** $\mathrm{AF}(T) = \Delta C_A(T) / I(T)$.

## Depends on

- [Linear multi-reservoir carbon-cycle impulse response function](multi-reservoir-carbon-impulse-response.md)

## Proof depends on

- [Linear multi-reservoir carbon-cycle impulse response function](multi-reservoir-carbon-impulse-response.md)

## Sources

- F. Joos et al., *Carbon dioxide and climate impulse response functions for the computation of greenhouse gas metrics: a multi-model analysis*, Atmos. Chem. Phys. 13(5) (2013), 2793–2825, Section 2, [DOI:10.5194/acp-13-2793-2013](https://doi.org/10.5194/acp-13-2793-2013).
- M. R. Raupach, *The exponential eigenmodes of the carbon–climate system, and their implications for ratios of responses to forcings*, Earth Syst. Dyn. 4(1) (2013), 31–49, Section 2, [DOI:10.5194/esd-4-31-2013](https://doi.org/10.5194/esd-4-31-2013).
