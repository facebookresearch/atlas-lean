# Exchanging the two alleles negates the allelic fold change

For all real `eRef` and
`eAlt`, `allelicFoldChange eAlt eRef = -allelicFoldChange eRef eAlt`: taking the alternative
allele as the reference changes only the sign of the allelic fold change.

## Sources

- P. Mohammadi, S. E. Castel, A. A. Brown and T. Lappalainen, *Quantifying the regulatory effect size of cis-acting genetic variation using allelic fold change*, Genome Research 27 (2017), 1872–1884, Box 4 (`s_{i,j} = -s_{j,i}`), <https://doi.org/10.1101/gr.216747.116>.
