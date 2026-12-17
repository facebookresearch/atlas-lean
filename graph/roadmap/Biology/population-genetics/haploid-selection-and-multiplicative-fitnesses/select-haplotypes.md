# Haploid two-locus selection

One generation of haploid selection on the haplotype
frequencies `P` with haplotype fitnesses `B`: `P'(i, j) = P(i, j) B i j / ∑ P(k, l) B k l`
(`MathlibExt.Biology.PopulationGenetics.Selection.select` with fitness `(i, j) ↦ B i j`).
