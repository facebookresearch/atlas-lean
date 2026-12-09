# Membership lower bound, fixed size

Let `(const, mem)` be a membership data structure
for `k`-mers over an alphabet of size `σ` that stores every set of `n` distinct `k`-mers in
exactly `b` bits. Then `C(σ^k, n) ≤ 2 ^ b`: the `C(σ^k, n)` sets of `n` `k`-mers need pairwise
distinct bit strings.

## Sources

- R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4), Section 6.
