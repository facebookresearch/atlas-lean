# Merging UMIs at Hamming distance one

In droplet single-cell sequencing, each captured transcript molecule is tagged with a short random sequence, its unique molecular identifier (UMI). Sequencing errors can turn one UMI into a near copy of another. This page describes how such UMIs are corrected before molecules are counted.

Each read carries a cell barcode, a UMI (a random sequence of fixed length over $\{A, C, G, T\}$), and a gene to which its cDNA insert is assigned. For two UMIs of the same length, the Hamming distance is the number of positions at which they differ. The reads of a UMI are the reads that carry it together with the given cell barcode and gene.

**Definition.** UMIs are corrected as follows: within the same cell barcode and gene, a UMI at Hamming distance one from a UMI with more reads is merged into it.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. X. Y. Zheng et al., "Massively parallel digital transcriptional profiling of single cells", Nature Communications 8 (2017), 14049, Methods, section "Alignment, barcode assignment and UMI counting", paragraph on UMI filtering, <https://doi.org/10.1038/ncomms14049>, PMCID: PMC5241818.
