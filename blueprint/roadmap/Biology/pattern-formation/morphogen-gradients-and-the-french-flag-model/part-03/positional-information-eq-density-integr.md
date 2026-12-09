# Positional information as a nested density integral

Let `μ` be the joint law of
embryonic position in `[0, L]` and a noisy, possibly multigene readout in `ℝ^k`, with normalized
measurable densities: the prior `pX` (possibly nonuniform), the conditional readout density
`pCond` and the readout marginal `marginalDensity k L pX pCond`. If `μ` is absolutely continuous
with respect to the product of its actual marginals and the stated integrability conditions hold,
then the mutual information `InformationTheory.measureMutualInformation μ`, in bits, is finite,
equals the nested density-ratio integral `densityInformation k L pX pCond`, and is nonnegative.

For a scalar Gaussian channel with a uniform prior, a smooth strictly monotone mean profile,
measurable positive noise, a nonzero derivative and log-integrability, the local positional error
`noise x / |deriv mean x|` is positive on `[0, L]`, its local Gaussian error entropy is integrable
on `[0, L]`, and `gaussianApproximation L mean noise` equals
$\log_2 L - \frac{1}{L} \int_0^L \log_2\bigl(\sqrt{2 \pi e}\, \sigma_x(x)\bigr)\, dx$, where
$\sigma_x(x)$ is `noise x / |deriv mean x|`. The approximation is intended for the regime
`noise x ≪ |deriv mean x| * L`; no small-noise cutoff or approximation-error bound is asserted, and
the approximation is not identified with the exact mutual information.

## Sources

- J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor and W. Bialek, "Positional information, in bits", PNAS 110(41) (2013), 16301–16308, Eqs. (1)–(4), https://doi.org/10.1073/pnas.1315642110.
- G. Tkačik and T. Gregor, "The many bits of positional information", Development 148(2) (2021), dev176065, Box 1, https://doi.org/10.1242/dev.176065.
