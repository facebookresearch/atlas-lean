# The ancestral partition of a sample

For a list of cells and a partition `Δ` of `Fin n`,
the probability that `n` cells drawn uniformly without replacement (an injection
`f : Fin n ↪ Fin #cells`) have partition `Δ` by common ancestry at time `0`, two sampled cells
being in one block when they carry the same ancestor index. It is the number of such injections
divided by the number `#cells (#cells - 1) ⋯ (#cells - n + 1)` of all injections
(`Nat.descFactorial`); with fewer than `n` cells it is `0` (`sampleAncestryProb_of_lt`).

## Sources

- Leviyang (2012), arXiv:1108.0686v1, §2.4.
