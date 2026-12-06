# Poisson excess relative risk model and the SUMA dose-error model

**ERR model.** For person-year $i$ with follow-up time $t_i$, exposures $X_{1,i}$ (uncertain dose) and $X_{2,i}$ (known dose), background covariates $C_{\cdot,i}$ and effect modifiers $A_{\cdot,i}$, the hazard is

$$h_i = \exp(a_0 + a_1C_{1,i} + a_2C_{2,i} + a_3C_{3,i})\big(1 + b_1X_{1,i}\exp(a_4A_{1,i} + a_5A_{2,i}) + b_2X_{2,i}\big),$$

an instance of $h(t) = \mathrm{background}(t)\,(1 + \sum_i b_iX_i(t)\,\mathrm{modifier}_i(t))$; event counts are Poisson with mean $t_ih_i$ (the piecewise-exponential survival likelihood equals the Poisson likelihood up to a constant).

**SUMA dose-error model.** The true dose $X_i$ relates to its Monte Carlo mean $Z_i = E(X_i)$ (a Berkson model) through shared (S) and unshared, multiplicative (M) and additive (A) errors,

$$X_i = \epsilon_{SM}\,\epsilon_{M,i}\,Z_i + \epsilon_{SA} + \epsilon_{A,i}, \qquad E\epsilon_{SM} = E\epsilon_{M,i} = 1,\; E\epsilon_{SA} = E\epsilon_{A,i} = 0.$$

## Expansion

The score is linear in the observed counts, whose conditional mean depends on the true dose; averaging over the dose replicates adds to the Poisson variance a term quadratic in $b_1$ through the dose covariance, which is dense when errors are shared. The resulting corrected variance and its efficient computation are stated on [SUMA-corrected variance for the Poisson excess relative risk model](poisson-err-suma-corrected-variance.md) and [Efficient computation of the transformed dose covariance](suma-covariance-computation.md).

Statement prerequisites:

- [Poisson likelihood](../../../../../Probability/hypothesis-testing/monotone-likelihood-ratio/poisson-lik.md)
- [Fisher information](../../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)

## Sources

- Z. Zhang, D. L. Preston, M. Sokolnikov, B. A. Napier, M. Degteva, B. Moroz, V. Vostrotin, E. Shiskina, A. Birchall, D. O. Stram, "Correction of confidence intervals in excess relative risk models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017) e0174641, Data and methods, Eq (1), SUMA model, Eqs (2)–(4) and the efficient-calculation identity, <https://doi.org/10.1371/journal.pone.0174641>, PMCID PMC5378348.
