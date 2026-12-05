# Forward sampling scheme

A sampling scheme `f` maps each window `W` of
`w + k - 1` characters to the start `f W ∈ {0, …, w - 1}` of a `k`-mer of `W`. It is forward when
the absolute selected position never decreases from a window to the next: for every context `c`
with first window `W` and second window `W'`, `f W ≤ f W' + 1`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended mod-minimizer", proof of Theorem 1 (forward schemes), and Section "Analysis" of the open-closed minimizer. https://doi.org/10.1186/s13015-025-00270-0
