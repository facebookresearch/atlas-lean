# Contractive linear map of bounded spectral integration

Let `E` be a strongly
countably additive projection-valued measure on a measurable space `X` acting on a complete
complex Hilbert space `H`. The map `spectralIntegralCLM E` is complex-linear in the bounded
measurable function `f : X → ℂ`. Its value is the operator `spectralIntegral E f` by
`spectralIntegralCLM_apply`. The bound `‖spectralIntegral E f‖ ≤ ‖f‖∞` from
`norm_spectralIntegral_le` implies `‖spectralIntegralCLM E‖ ≤ 1`.
