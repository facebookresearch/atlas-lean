# Thinned Poisson Point Process

For a finite intensity `μ₀` with total mass `m = μ₀(E)` and a retention function
`ρ : E → [0, 1]`, the measure on counting measures that is the sum over `n` of `exp(-m) / n!`
times `Measure.bind` of `μ₀ⁿ` with the following pointwise assignment of measures: given points
`x 1, …, x n`, draw independent Bernoulli marks with keep probabilities `ρ (x i)`, and return
the counting measure of the points whose mark is `true`, with multiplicity. For measurable `ρ`,
this is the law of the points of the mixed-binomial Poisson construction retained independently
given their locations, with keep probability `ρ(x)` (Last and Penrose, Definition 5.7).
