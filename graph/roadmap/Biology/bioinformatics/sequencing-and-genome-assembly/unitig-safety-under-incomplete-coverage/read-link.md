# Consecutive overlapping reads

For read intervals `r = [r₁, r₂)` and `s = [s₁, s₂)` of
genome positions, given as pairs `(r₁, r₂)`, `s` follows `r` when `r₁ ≤ s₁`, `r₂ ≤ s₂` and the two
overlap in at least `k - 1` positions, `s₁ + (k - 1) ≤ r₂`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs: consecutive intervals overlap by at least `k - 1`).
