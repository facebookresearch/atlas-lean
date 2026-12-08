# Conflicting walk

For a graph `H` on the SNPs, a walk `c` of `H` is conflicting for `M`
when no phasing `h : S → Bool` satisfies
`majorityPhase M d.fst d.snd = some (h d.fst == h d.snd)` for every dart `d` of `c`.

## Sources

- D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2.1.
