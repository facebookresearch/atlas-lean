# Intermediate threshold of a PSSM search

For a PSSM `M` of length `m` over a finite
nonempty alphabet, a score threshold `th` and a depth `d ∈ [0, m - 1]`, the intermediate
threshold is `th_d = th - σ_d`, where `σ_d = ∑_{h = d + 1}^{m - 1} max_a M(h, a)` is the sum of
the column maxima of the positions after `d` (`best M (remaining d.succ)`).

## Sources

- M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section "PSSMs and lookahead scoring: LAsearch", before Lemma 1, <https://doi.org/10.1186/1471-2105-7-389>.
