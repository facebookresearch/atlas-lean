# Prefix score of a word under a PSSM

For a PSSM `M` of length `m`, a word
`w = w₀ ⋯ w_{m-1}` and a depth `d ∈ [0, m - 1]`, the prefix score of depth `d` is
`pfxsc_d(w, M) = ∑_{h = 0}^{d} M(h, w_h)`.

## Sources

- M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section "PSSMs and lookahead scoring: LAsearch", before Lemma 1, <https://doi.org/10.1186/1471-2105-7-389>.
