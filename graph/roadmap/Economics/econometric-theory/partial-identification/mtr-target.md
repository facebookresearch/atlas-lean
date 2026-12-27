# Weighted marginal treatment response target

In the normalized model, take a measure
$\mu$ restricted to $[0,1]$ and two given real weights $w_d(u,z)$ on ranks and covariates.
The target is the sum over treatment states of the expectations of the integrals of
$m_d(u,X)w_d(u,Z)$ against $\mu$. The identified weights are supplied as inputs.
This formula uses the chosen versions of the responses, including at atoms of $\mu$. It
represents a finite target when the inner integrals exist almost surely and are integrable
as functions of the observations. Each nonintegrable Bochner integral defaults to zero.

## Sources

- [M. Mogstad, A. Santos and A. Torgovitsky, *Using instrumental variables for inference about policy relevant treatment parameters* (§2.2, (6))](<https://doi.org/10.3982/ECTA15463>) (not read; unverified).
