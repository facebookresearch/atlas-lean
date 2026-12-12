# Overlap multigraph `O_k(R)`

The vertices are the read indices `i`, labelled by the reads
`R i`. There is one arc `(i, j, ℓ)` from `i` to `j` for each suffix–prefix match
`SuffixPrefixMatch.IsSPM` of length `ℓ ≥ k` from `R i` to `R j`, that is, for each `ℓ ≥ k` with
`1 ≤ ℓ < min |R i| |R j|` such that the last `ℓ` letters of `R i` are the first `ℓ` letters of
`R j`. The arc has weight `|R i| - ℓ`.

## Sources

- C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly", Bioinformatics 39(3) (2023), btad124, Section 2.2.
