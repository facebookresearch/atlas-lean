# The marginal probability of the compound model

For every `φ`, the measure obtained by
binding the tilted measure `volume.tilted φ` with the Poisson law of rate `e^η` gives `{x}` the
mass `P_φ(x)`. When `e^{φ}` is integrable this is the compound law: draw a latent log-rate `η`
with density `e^{φ} / ∫ e^{φ}`, then a count from the Poisson law with rate `e^η`; the count is
`x` with probability `P_φ(x)`. Otherwise the tilted measure is `0`, and both sides are `0`.
