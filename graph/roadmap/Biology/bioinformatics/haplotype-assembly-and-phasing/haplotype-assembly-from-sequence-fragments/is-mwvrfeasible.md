# Minimum weighted vertex removal, feasibility

For SNP weights `w : S → ℕ`,
`IsMWVRFeasible M w K` holds when some finite set `L` of SNPs has `∑ k ∈ L, w k ≤ K` and some
phasing `h` satisfies `majorityPhase M k l = some (h k == h l)` for all adjacent SNPs `k`, `l`
of the compass graph outside `L`.

## Sources

- D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (conditions (i)–(iii) of MWVR).
