# Mod-sampling sets are universal

For a finite alphabet, `w ≥ 1`, `t ≤ k` with
`t ≡ k (mod w)` and every order `ord` on `t`-mers, the set of words of length `k` whose leftmost
smallest `t`-mer starts at a position divisible by `w` is a universal set for window size `w`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended mod-minimizer" (mod-sampling samples the `k`-mer at position `x mod w`, where `x` is the position of the smallest `t`-mer, Algorithm 4); universal sets: G. Marçais, D. DeBlasio, C. Kingsford, *Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.5. https://doi.org/10.1186/s13015-025-00270-0
