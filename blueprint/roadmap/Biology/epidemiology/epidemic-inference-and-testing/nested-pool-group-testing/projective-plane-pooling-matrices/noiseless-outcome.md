# Noiseless outcomes of a pooling matrix

For a binary pooling matrix `H : Matrix ι α Bool`
(`H i j = true` when sample `j` goes into pool `i`) and the states `x : α → Bool` of the samples
(`x j = true` when sample `j` is positive), pool `i` tests positive exactly when it contains a
positive sample: `noiselessOutcome H x i = true` if and only if `H i j = true` and `x j = true`
for some sample `j`.

## Sources

- Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section II-A: the noiseless model `y = H x` over the Boolean algebra.
