# Squared sample distance covariance for two SNPs

For $n$ pairs of minor allele counts,
form each locus's matrix of pairwise distances with the same metric at both loci. Replace each
entry by the row mean plus the column mean minus the entry and the grand mean. The statistic
is the sum of the entrywise products of the two resulting matrices divided by $n^2$, with
value zero for the empty sample.

## Sources

- [F. Castro-Prado et al., *Testing for genetic interactions in complex disease with distance correlation* (arXiv:2012.05285v3, §§3.1–3.2)](<https://arxiv.org/abs/2012.05285v3>) (not read; unverified).
