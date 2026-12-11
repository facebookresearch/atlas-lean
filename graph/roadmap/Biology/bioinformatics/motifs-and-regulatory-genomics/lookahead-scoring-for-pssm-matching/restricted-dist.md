# Restricted score distribution of an integer PSSM

For an integer-valued PSSM `Z` of length
`m` over a finite nonempty alphabet, letter weights `q` and an integer threshold `t`, the restricted
column recursion starts from the point mass at score `0` and, for each position `k = 0, …, m - 1`
in turn, replaces the current distribution `Q` by `u ↦ ∑_b q(b) Q(u - Z(k, b))` restricted to the
scores `u ≥ th_k`, the intermediate threshold of `t` at depth `k` for `Z` read as a real PSSM.

## Sources

- M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, sections "Evaluation with dynamic programming" and "Restricted probability computation", <https://doi.org/10.1186/1471-2105-7-389>.
