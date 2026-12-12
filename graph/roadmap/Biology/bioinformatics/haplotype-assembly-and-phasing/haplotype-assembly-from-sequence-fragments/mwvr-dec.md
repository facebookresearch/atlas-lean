# MWVR as a decision problem

A bitstring is accepted exactly when it decodes to an instance
`((m, rows, K), ws)` whose matrix part is well formed, with `ws` of length `m`, and such that
`IsMWVRFeasible (matrixOf i.1) (fun k => i.2.getD k 0) K` holds.

## Sources

- D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (MWVR).
