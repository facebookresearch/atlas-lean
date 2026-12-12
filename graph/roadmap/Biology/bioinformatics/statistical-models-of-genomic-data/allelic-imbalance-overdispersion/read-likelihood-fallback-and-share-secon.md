# Q93 fallback and likelihood-share second pass for HLA allele typing

For ends of lengths
`n` and `m` and any reference bases, the fallback `unalignedPenalty n m = (10^(-9.3)/3)^(n+m)`
is the least probability that `emission` at quality 93 gives to any base calls on both ends.
For a nonempty finite panel of candidates, positive priors and positive pair likelihoods, a
first allele `w` maximizes the posterior; every likelihood-share weight lies in `[0, 1]`; and a
second allele maximizes `shareLogScore` after `w`. Ties are allowed, and the two alleles need
not be distinct.

## Sources

- S. A. Shukla, M. S. Rooney, M. Rajasagi, G. Tiao, P. M. Dixon, M. S. Lawrence et al., "Comprehensive analysis of cancer-associated somatic mutations in class I HLA genes", Nature Biotechnology (2015), Online Methods, "Allele inference", https://doi.org/10.1038/nbt.3344.
