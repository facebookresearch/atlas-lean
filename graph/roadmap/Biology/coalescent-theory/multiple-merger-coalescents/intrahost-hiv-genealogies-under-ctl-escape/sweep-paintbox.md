# The paintbox `Ξ_{A,i}`

**The paintbox `Ξ_{A,i}`** (Leviyang 2012, Definition 1) acting on the partitions of a sample
of `n` lineages: draw `K` with the Poisson law of mean `A`, weights `Γ_1, …, Γ_K` independent with
the law `sweepWeightLaw e Δk i` of `Γ^{(i)}`, paint each block independently with colour `j` with
probability `Γ_j / ∑_{j'} Γ_{j'}`, and merge the blocks of each colour
(`ProbabilityTheory.Paintbox.poissonPaintMatrix`; nothing merges when the weights sum to `0`,
where the source's painting probabilities are undefined).

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Definition 1 and Eqs. (3.14)–(3.15).
