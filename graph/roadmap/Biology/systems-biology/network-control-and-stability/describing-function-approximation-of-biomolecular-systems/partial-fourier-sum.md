# Partial Fourier Sum

Truncation of the Fourier series of `f : ℝ → ℂ` at frequency `ω₀ > 0` to the
first `m` harmonics: `fₘ(t) = ∑_{|n| ≤ m} Cₙ e^{inω₀t}`, where
`Cₙ = (1/T) ∫_{-T/2}^{T/2} f(t) e^{-inω₀t} dt` is the `n`-th Fourier coefficient of `f` on
`[-T/2, T/2]`, with period `T = 2π / ω₀`. For `m = 1` this is the first-harmonic
(describing-function) approximation.
