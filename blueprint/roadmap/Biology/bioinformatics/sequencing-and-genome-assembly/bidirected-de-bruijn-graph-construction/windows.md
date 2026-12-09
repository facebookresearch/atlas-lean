# Windows of a sequence

For `u : ℕ → α` and natural numbers `k` and `t`, the list
`[factor u k 0, …, factor u k (t - 1)]` of the `t` length-`k` windows, in order of position.
A window is read as the edge of the de Bruijn graph of order `k - 1` from its first `k - 1`
letters to its last `k - 1` letters.

## Sources

- Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (de Bruijn graph; the length of a sequence is its number of k-mers).
