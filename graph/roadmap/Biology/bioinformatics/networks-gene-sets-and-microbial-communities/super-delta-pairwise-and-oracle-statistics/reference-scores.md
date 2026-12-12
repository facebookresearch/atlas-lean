# Reference Scores

For two real arrays, a target `i` and a list of genes with decidable equality, return
`[pairT(A,B,i,k) | k in panel]` after keeping the first occurrence of each gene and deleting
`i`. Distinct genes with equal scores still contribute separate entries.
