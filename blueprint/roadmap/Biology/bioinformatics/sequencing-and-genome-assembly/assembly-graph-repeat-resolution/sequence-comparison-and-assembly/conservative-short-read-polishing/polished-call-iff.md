# Polished Call iff

A two-ended variant of Polypolish's fractional-depth pileup rule, for a finite collection of
aligned short reads, with every alignment reported and each read's alignment collection
nonempty. Polypolish trims the terminal homopolymer run plus one base at the end of each
alignment; this variant trims them at both ends. Each surviving alignment supplies an empty
deletion observation, one base, or an insertion string; its count is unweighted and its depth
contribution is the reciprocal of its read's full reported alignment count. Counts and depth use
the same surviving coverage, including deletions, which can be valid replacement calls.

For `0 < φInv < φVal` and `nMin ≥ 1`, a token is valid strictly above
`max (φVal * depth) nMin`, and invalid strictly below `φInv * depth`. Replace the current call
exactly when the replacement is the unique valid token, differs from the current call, and all
other tokens present in the pileup are invalid. Otherwise retain the current call.
The default parameters `(φVal, φInv, nMin) = (1/2, 1/5, 5)` are
`Cslib.Bioinformatics.Assembly.PileupPolishing.Params.default`.

With unique alignment at `x`, total counts equal fractional depth, and if also `φVal ≥ 1/2`, at
most one token is valid. These counting properties follow from the rule; the source states the
rule and the depth weighting.
A present token between the thresholds, including equality, is neither valid nor invalid and
blocks an edit. Select one surviving covered position for each reported alignment of a read:
the `depthContribution` terms used by `fractionalDepth` sum to one over those placements.
This coverage hypothesis excludes trimmed-away sites; the sum takes one contribution per
alignment, not all covered bases or the aggregated depths of possibly overlapping sites.
The source's repeat-depth comparison is approximate; full alignment counts at each repeat copy
remain unweighted.

## Sources

- R. R. Wick and K. E. Holt, "Polypolish: short-read polishing of long-read bacterial genome assemblies", PLoS Computational Biology (2022), e1009802, Results, "Implementation", https://doi.org/10.1371/journal.pcbi.1009802.
