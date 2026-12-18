# Sequential attachment density of a host genealogy

Zero unless `Admissible T i G`;
otherwise `ofReal (∏ j, τ⁻¹ * pairSurvival τ A_j / (1 - pairSurvival τ B_j))`, where `A_j` and
`B_j` are the `availableLength` of `partialEdges T i G j` from `leafAge T i j` to the
attachment age `(G j).2`, resp. to `T.infectionAge i`.
