# Pooled Variance sub

For arbitrary real vectors `x, r` of length `m` and `y, s` of length `n`, the pooled
variance `V` satisfies `V(x−r,y−s) = V(x,y) + V(r,s) − 2 pooledCov(x,r,y,s)`.
The identity includes zero degrees of freedom, with division by zero interpreted as zero.
