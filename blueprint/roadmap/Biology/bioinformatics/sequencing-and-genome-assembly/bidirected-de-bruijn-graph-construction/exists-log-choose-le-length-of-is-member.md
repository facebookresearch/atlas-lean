# Membership lower bound, worst case over variable-length encodings

Let `(const, mem)` be
a membership data structure for `k`-mers over an alphabet of size `σ` and let `n ≤ σ^k`. Some
set `S` of `n` distinct `k`-mers is stored in at least `⌊log₂ C(σ^k, n)⌋ = ⌊L(n, k)⌋` bits
(`Nat.log 2` is the floor of the base-2 logarithm): there are fewer than `2 ^ b` bit strings of
length less than `b`.

## Sources

- R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4), Section 6.
