# Cell type proportions in the linear mixture model

**Cell type proportions in the linear mixture model** (Newman et al. 2019, Methods, "Overview
of CIBERSORTx analytical framework", Equation (1)). Let `F` be a fractional abundance matrix for
a nonnegative `n × c` signature matrix `B` and nonnegative `n × k` bulk profiles `M'`
(`IsFractionalAbundance`). If the column of sample `j` satisfies the normalization
`∑ t, F t j = 1`, then it is a vector of cell type proportions with respect to the cell types
represented in `B`: its entries are nonnegative, sum to one and so lie in `[0, 1]`, and the bulk
profile of sample `j` is the mixture `M'.col j = ∑ t, F t j • B.col t` of the signature profiles
with these proportions as weights.
