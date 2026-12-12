# Efficiency of the data-driven one-step ODE estimator

For a fixed nonempty finite
smoothing grid, every deterministic grid sequence supplies a root-n consistent start.
Both the empirical Newton update and the Gauss–Newton update, selected by residual sum of
squares, converge after root-n scaling to the centered Gaussian with inverse least-squares
information covariance. This is the nonlinear least-squares limit covariance discussed in
Remark 2 of the source, with reference to van der Vaart, Example 5.27.

Parameter regularity is imposed on an open neighborhood of the compact parameter set, with
joint continuity in parameter and time of parameter derivatives through order three; no
additional time smoothness is imposed. The true parameter belongs to the compact parameter set.
Estimators and selectors are measurable, and any residual-minimizing tie choice is allowed.
When a finite-sample correction matrix `A` is singular, `A⁻¹` is taken to be `0`. Assume
`T > 0` and `d > 0`; for every `η = (ξ, θ)` in the neighborhood, `x(η, ·)` solves
`ẋ = F(x, θ)`, `x(η, 0) = ξ` on `[0, T]`; the observation times are i.i.d. with a law supported
on `[0, T]`; the errors are i.i.d. with mean `0`, finite second moment and variance `σ² > 0`,
independent of the times; and the information matrix at `η₀` is nonsingular.

## Sources

- I. Dattner and S. Gugushvili, "Application of one-step method to parameter estimation in ODE models", Statistica Neerlandica (2018), equations (4)–(13), Theorem 1 and Remarks 2 and 4, https://doi.org/10.1111/stan.12124.
