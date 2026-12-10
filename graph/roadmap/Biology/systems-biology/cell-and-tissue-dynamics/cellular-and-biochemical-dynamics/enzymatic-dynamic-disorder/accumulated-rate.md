# Accumulated Rate

Integrated catalytic rate along the speed-`c` trajectory `X`, from time `0` to `t`.
Nonnegative time is supplied by `Real.toNNReal`; on the substrate time domain `t ≥ 0`,
the integrand evaluates the enzyme at time `c * u`.
