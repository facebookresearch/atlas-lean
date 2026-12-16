# Erlang Growth Conversion

The Erlang growth-rate conversion
`r / γ * (1 + r / (m * σ)) ^ m / (1 - (1 + r / (n * γ)) ^ (-n))`, for latent and infectious
shapes `m`, `n` with means `1 / σ`, `1 / γ`. For `m, n ≥ 1`, `σ, γ, r > 0`, independent latent
and infectious periods and constant infectivity while infectious, it is the reproduction number
implied by the growth rate `r` (`reproductionNumber_erlang`).
