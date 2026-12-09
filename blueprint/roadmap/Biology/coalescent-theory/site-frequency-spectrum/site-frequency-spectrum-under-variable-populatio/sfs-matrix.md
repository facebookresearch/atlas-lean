# Sfs Matrix

For a sample of size `n`, entry `(i,m)` is `classWeight n (i+1) (m+2)`, the
coefficient of first mean `c_{m+2}` in class `i+1`. Equivalently it sums
`K(n,i+1,j+2) R[n,m+2] L[m+2,j+2]` over `j : Fin (n−1)`; `j+2` is the actual lineage count.
Here `K` is the branch kernel, `R,L` the block-count eigenvectors. The Genetics appendix
attributes the recurrence for this transform to Polanski and Kimmel (2003), equations 13–15.
