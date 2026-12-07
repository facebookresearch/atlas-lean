# Proposition 2 for heterochronous genealogies

**Proposition 2 for heterochronous genealogies** (Kim, Rosenberg and Palacios 2020): the
statement that for `m ≥ 2` sampling events, `d₁ʷ` and `d₂ʷ` are the distances of metric space
structures on ranked genealogies with `n` leaves and `m` sampling events.

This is stated as a proposition, not asserted: the source's argument leaves the case `m ≥ 2` open.
Since `d₁ʷ` and `d₂ʷ` are the distances of pseudometric space structures (`pseudoMetricSpaceDw₁`,
`pseudoMetricSpaceDw₂`), the statement holds exactly when two such genealogies with the same matrix
`F ∘ W` on and below the diagonal are equal; `eq_of_weighted_eq` proves that when the diagonals of
their F matrices agree, as they do for one sampling event. The source's proof (SI Appendix,
section 2) recovers the change-point times from the first column of `F ∘ W`, which determines them
only when a child of the root persists to the most recent interval.
