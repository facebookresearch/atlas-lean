# Mod-sampling set of words

For a finite alphabet, a window size `w` and an order
`ord : (Fin t → α) → ℝ` on `t`-mers, it is the set of words `m` of length `k` whose leftmost
smallest `t`-mer starts at a position divisible by `w`: `minimizerPos ord m % w = 0`. For `w = 0`
the condition reads `minimizerPos ord m = 0`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended mod-minimizer" (mod-sampling selects the `k`-mer starting at `x mod w`, where `x` is the start of the smallest `t`-mer). https://doi.org/10.1186/s13015-025-00270-0
