# Local projections and VARs

For a covariance-stationary, purely nondeterministic vector time series with an everywhere nonsingular spectral density, absolutely summable Wold coefficients, an invertible VAR($\infty$) representation with absolutely summable inverse and a positive definite innovation covariance, the impulse response of $y_t$ to $x_t$ estimated by local projections with controls $r_t$ and the response from a recursive VAR($\infty$) ordered with $r_t$ first are proportional at every horizon, with a constant equal to the standard deviation of the LP innovation $\tilde x_t$, the residual of $x_t$ after linear projection on $r_t$ and the past, assumed to have positive variance.

## Idea

A local projection regresses a future outcome directly on today's variable and controls; a recursive VAR iterates a one-step forecasting model and rotates its innovations by a Cholesky factor. Both are linear functions of the same projections of the data on its past, which is why their population impulse responses agree up to scale. The source draws consequences for structural identification and finite-lag estimation; those results are not stated here.

## Statements

- [Local projections and VARs estimate the same impulse responses](lp-var-equivalence.md)
- [Local projection and recursive VAR impulse responses](lp-and-var-impulse-responses.md): the set-up and the two impulse response functions

## Sources

- M. Plagborg-Møller and C. K. Wolf, "Local projections and VARs estimate the same impulse responses", *Econometrica* 89(2):955–980, 2021, <https://doi.org/10.3982/ECTA17813>, Section 2.1.
