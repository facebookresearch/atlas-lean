# Position of the leftmost smallest `t`-mer

An order on `t`-mers is a map
`ord : (Fin t → α) → ℝ`, with `x` ranked first when `ord x ≤ ord y`. For a string `s` of length `n`,
this is the least start `x` with `x + t ≤ n` whose `t`-mer satisfies
`ord (s[x..x+t)) ≤ ord (s[z..z+t))` for every start `z` with `z + t ≤ n`, so ties go to the
leftmost `t`-mer. It is the `sInf` of that set of starts; when `t > n` the set is empty and
Lean's convention `sInf ∅ = 0` gives `0`. Windows (`n = w + k - 1`) and contexts (`n = w + k`)
use the same function.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (orders) and Section "The open-closed minimizer" (leftmost smallest `k`-mer of the random minimizer). https://doi.org/10.1186/s13015-025-00270-0
