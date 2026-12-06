# Expected particular density

For a sampling scheme `f` over a finite alphabet
`α` of size `σ`, it is the average of `particularDensity f s` over all `σ ^ (m + w + k - 1)`
strings `s` of length `m + (w + k - 1)`, that is over a string of i.i.d. uniform characters. Over
an empty type of strings Lean's average `𝔼` is `0`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (density as expected particular density). https://doi.org/10.1186/s13015-025-00270-0
