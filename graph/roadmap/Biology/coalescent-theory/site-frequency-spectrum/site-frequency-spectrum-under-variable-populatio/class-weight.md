# Class Weight

The coefficient of first waiting time `cₘ` in class `b` is the sum over states `k = 2,…,n`
of `sfsKernel n b k * (R[n,m] * L[m,k])`, using the right and left block-count eigenvectors.
The spectral interpretation is for `1 ≤ b < n` and `2 ≤ m ≤ n`. States zero and one contribute
zero to the sum; the coefficients need not all be positive.
