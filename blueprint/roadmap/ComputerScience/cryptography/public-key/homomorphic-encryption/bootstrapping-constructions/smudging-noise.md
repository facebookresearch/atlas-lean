# Uniform integer smudging noise

`smudgingNoise Bsm` is the uniform distribution on the
integer interval `I = {-Bsm, …, Bsm}`, as a `PMF ℤ` via
`Cslib.Probability.PMF.uniformOfFinset`. The interval has cardinality `2 * Bsm + 1`
(`Int.card_Icc`).
