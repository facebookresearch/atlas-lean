# Sig score of a composite motif with independent Poisson counts

Let `P` be a probability
measure, and let `M` be a composite motif whose instantiation counts `X i`, `i ∈ M`, are
independent Poisson random variables with means `r i`, with observed counts `k i` and
`k = ∑_{i ∈ M} k i ≥ 1`. Then the Sig score (`sigScore`) of `M` is
`Sig(M) = -log (1 - F_{k-1}(∑_{i ∈ M} r i))`, where
`F_j(x) = ∑_{l ≤ j} e^{-x} x^l / l!` is the Poisson distribution function (`poissonCDF`).

## Sources

- J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7 (2006), 254, Observation 1 and Eqs. (2)–(4), with the Poisson tail of Eq. (2) summed to infinity, as the source does; the form `1 - F_{k-1}` rewrites that tail.
