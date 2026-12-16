# Probability for a uniformly random string

For a property `P` of strings of
length `n` over a finite alphabet `α` of size `σ`, it is `#{c ∈ αⁿ : P c} / σⁿ`, the probability
that a string of `n` i.i.d. uniform characters satisfies `P`. When `σ = 0` and `n > 0`, Lean's
convention `x / 0 = 0` gives `0`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (strings of i.i.d. uniform characters). https://doi.org/10.1186/s13015-025-00270-0
