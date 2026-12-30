# Poisson log-concave read-count model and quadrature estimation

The independent latent log-rates have law `Measure.pi (fun _ => volume.tilted φ)`,
whose one-base density is `exp (φ λ) / ∫ t, exp (φ t)`. Given the log-rates, counts
are independent Poisson variables with rates `exp λ`. Their compound marginal is
`marginal φ x`, the ratio of Lebesgue integrals
`(∫ λ, exp (x * λ - exp λ) / x! * exp (φ λ)) / ∫ λ, exp (φ λ)`.
Integrability of `exp ∘ φ` supplies the normalizable density assumed by the source.

The `Q + 1` points form a nonempty equally spaced grid with any real step `h` (no `h > 0` assumption is needed for the concavity and quadrature properties). The finite
histogram `n` includes zero-read bases. Replacing integrals by unweighted sums gives
`gridMarginal` and `gridLogLikelihood`; the estimate maximizes the latter over
`concaveSequences Q`. Samples of a concave `φ` satisfy this constraint.
For every grid log-density `ψ`, the coordinate derivative is posterior expected
occupancy minus prior predicted occupancy, with Poisson weights
`exp (x * η q - exp (η q)) / x!`.

Concave regression supplies the Euclidean projection used in accelerated proximal
ascent. Positive step sizes and nonnegative momentum below one are input parameters;
the statement specifies feasible updates, without an optimality or convergence claim
for the iterates. An estimate is characterized by `IsMaximumLikelihoodEstimate`.

## Sources

- T. B. Hashimoto, M. D. Edwards and D. K. Gifford, "Universal count correction for high-throughput sequencing", PLoS Computational Biology 10 (2014), e1003494, Results "Read counts in sequencing data are highly overdispersed" and Methods "Poisson log-concave distributions", https://doi.org/10.1371/journal.pcbi.1003494, PMCID PMC3945112.
