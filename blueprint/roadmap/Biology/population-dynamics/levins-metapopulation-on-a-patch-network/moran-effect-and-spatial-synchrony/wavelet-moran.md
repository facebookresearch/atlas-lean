# Wavelet Moran relation and synchrony attribution

**Wavelet Moran relation and synchrony attribution**, at an arbitrary fixed timescale,
with the interacting-driver decomposition.

This is an exact finite-array specialization: independence is represented by vanishing
complex time cross moments. In particular, `h_noise_spatial` requires distinct locations'
residuals to be orthogonal, and the other orthogonality hypotheses separate the fitted
model, additional influences, and residual noise at every pair of locations. These are
stronger sample conditions than probabilistic independence; independence alone does not
make observed finite-sample cross moments vanish. A response is decomposed into `a` times
the normalized fitted model, an additional influence `extra`, and residual noise `noise`.
With unit response and model power, coherence equals `a`, and response synchrony is
attributable synchrony plus additional synchrony plus `power noise / N`. Thus absence of
additional influences gives the source's approximation with an explicit error at most `1/N`,
and zero residual power gives exact equality. Strict excess requires positive additional
synchrony. The explained fraction is stated for positive response synchrony, with a zero
case separately.

`h_fit` maximizes squared spatial coherence over all positive, unit-power rescalings of
complex driver combinations. Coefficient moduli are effect strengths and arguments are
phase lags, expressed by their polar decomposition. A nonzero complex scalar changes the
normalized model by a unit phase and preserves both its synchrony and coherence magnitude.
The interaction sum uses ordered pairs. Pointwise aligned weighted mean fields reinforce,
while opposing ones cancel, strictly when some overlap is nonzero. For a finite surrogate
ensemble, unit phase factors with zero cross-driver phase moments remove the interactions
in the ensemble average; the common rescaling `c` is held fixed during randomization.

## Sources

- L. W. Sheppard, E. J. Defriez, P. C. Reid and D. C. Reuman, "Synchrony is more than its top-down and climatic parts: interacting Moran effects on phytoplankton in British seas", PLoS Computational Biology 15 (2019), e1006744, Methods Eq. 2, Appendix S14 theorem 1, Appendix S17 theorem 2, and Results Figs. 1 and 3, https://doi.org/10.1371/journal.pcbi.1006744.
