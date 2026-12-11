# Density of a forward scheme

For a finite nonempty alphabet and a forward
sampling scheme `f` (with `w + k - 1` characters per window), the density of `f` exists and equals
the probability that the two windows of a uniformly random context of `w + k` characters select
different `k`-mers.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, proof of Theorem 1 ("we can compute its density as the probability that a different `k`-mer is sampled from `W` and `W'`"). https://doi.org/10.1186/s13015-025-00270-0
