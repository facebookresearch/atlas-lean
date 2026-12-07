# Report Hits spec

If each input score is the computed `duplexScore` of its microRNA and target segment, the
greedy `reportHits` satisfies `PositionWeightedComplementarity`. In the unit-weight, linear-gap
special case, for every `g ≤ 0` the score reduces to Smith–Waterman on the unannotated strands.
