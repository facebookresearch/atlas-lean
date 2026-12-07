# Phase Free IBIS

Phase-free detection and relationship classification by IBIS: from two unphased diploid
samples on finitely many chromosomes at consecutive 64-marker biallelic windows, return the
opposite-homozygote IBD mismatch
sets and the missing-masked symmetric-difference IBD2 mismatch sets, with their sitewise
compatibility characterization and gene-dropping soundness. Scan sequentially from a clean
window, stopping at the first running-fraction exceedance, excessive per-window mismatches, or
chromosome end independently on each chromosome; trim to the last clean window, then apply
strict genetic-length and marker
minimums. IBD tolerates one mismatch per window (default 7 cM); IBD2 tolerates two (default 2 cM)
within IBD regions. Calling IBD2 only inside retained IBD segments is this formalization's choice,
not the source's rule: Seidman et al. (2020) track IBD2 segments side by side with IBD. The
remainder is IBD1. Genome-wide cM coverage gives `k1 / 4 + k2 / 2`;
add `0.00138`
and apply KING's degree intervals and duplicate/monozygotic-twin bound.

Each chromosome has a nonempty sequence of full windows and a nondecreasing genetic map;
the genotyped genome has positive total cM length.
All 64 sites per window enter the mismatch-fraction denominator, including missing sites.
Lengths use the first and last retained marker. Threshold and marker minimums remain user
parameters. The decimal correction is rounded from one quarter of the sixth-degree interval
width, not an exact equality. `Pedigree.ibdModel_kinship` identifies the existing pedigree-model
kinship target; no equality between detected coverage and true pedigree kinship is asserted.

## Sources

- D. N. Seidman et al., "Rapid, phase-free detection of long identity-by-descent segments enables effective relationship classification", American Journal of Human Genetics 106 (2020), 453–466, Material and methods, Equations 1–2 and "Relatedness Classification", https://doi.org/10.1016/j.ajhg.2020.02.012; A. Manichaikul et al., "Robust relationship inference in genome-wide association studies", Bioinformatics 26 (2010), 2867–2873, https://doi.org/10.1093/bioinformatics/btq559.
