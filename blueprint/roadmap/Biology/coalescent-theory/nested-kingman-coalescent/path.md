# Path

The **path** `t ↦ path c x ω t` of the nested Kingman coalescent with gene coalescence rate
`c` started at `x`, driven by the steps `ω` (of law `inputMeasure c`): the jump–hold chain with
jump law `jumpPMF c` and holding rate `holdRate c`. Almost surely under `inputMeasure c`, each
jump that is not fictitious merges two species or two gene lineages, so a path makes at most
`speciesCount x + geneCount x` such jumps, and from then on only fictitious steps of rate `1`;
for other driving steps, which the jump law gives probability `0`, a jump may go anywhere.
