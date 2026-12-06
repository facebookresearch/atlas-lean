# The leftmost smallest `t`-mer is a smallest `t`-mer

For an order `ord` on
`t`-mers and a string `s` of length `n` with `t ≤ n`, the start `y = minimizerPos ord s` satisfies
`y + t ≤ n`, its `t`-mer is at most every `t`-mer of `s` under `ord`, and it is strictly smaller
than every `t`-mer that starts before `y`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "The open-closed minimizer" (leftmost smallest `k`-mer). https://doi.org/10.1186/s13015-025-00270-0
