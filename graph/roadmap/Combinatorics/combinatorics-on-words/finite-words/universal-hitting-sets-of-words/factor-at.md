# Factor of a word at a start

For a word `s : Fin n → α` of length `n`, a length `k` and a
start `x` with `x + k ≤ n`, this is the factor `s[x..x+k)` of length `k`, the map
`j ↦ s (x + j)` on `Fin k`. Positions start at `0`.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", *Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.1 (the substring `S[i, ℓ]` of length `ℓ` starting at position `i`). https://doi.org/10.1093/bioinformatics/bty258
