# Counting reads sharing barcode, UMI and gene once

In droplet single-cell sequencing, PCR amplification produces many reads from one captured molecule. This page states which reads are treated as PCR duplicates of one another when molecules are counted for each cell and gene.

Each read carries a cell barcode, which indexes the droplet and so the cell, and a UMI, a random sequence that indexes the captured molecule. Each read is also assigned a gene, the gene to which its cDNA insert aligns.

**Definition.** In molecule counting, reads sharing barcode, UMI and gene are counted once.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. X. Y. Zheng et al., "Massively parallel digital transcriptional profiling of single cells", Nature Communications 8 (2017), 14049, Methods, section "Alignment, barcode assignment and UMI counting", paragraph on PCR duplicates, <https://doi.org/10.1038/ncomms14049>, PMCID: PMC5241818.
