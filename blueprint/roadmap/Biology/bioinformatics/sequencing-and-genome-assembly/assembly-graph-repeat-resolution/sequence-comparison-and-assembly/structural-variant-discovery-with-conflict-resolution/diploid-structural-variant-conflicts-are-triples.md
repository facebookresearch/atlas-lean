# Diploid structural-variant conflicts are triples

This page asks when structural-variant calls that conflict with one another can still all be correct. It looks at a diploid genome, which carries two haplotypes instead of one.

**Setting.** A candidate structural-variant (SV) cluster is a set of alignments of discordant paired-end reads that implies one SV. The SV is a deletion, insertion, inversion, or a transposon insertion from a known mobile-element family. Two clusters *conflict* in a haploid genome if one implied SV makes the other cluster's reads incoherent. A diploid genome has two copies of each chromosome, its two haplotypes, so every locus is represented twice.

**Proposition.** In a diploid genome two pairwise conflicting SVs can coexist on different haplotypes, but three pairwise conflicting SVs cannot.

## Expansion

This is the pigeonhole principle: two haplotypes can host at most two pairwise incompatible variants.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler, S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010) i350–i357, Section 4.1, <https://doi.org/10.1093/bioinformatics/btq216> (PMC2881400).
