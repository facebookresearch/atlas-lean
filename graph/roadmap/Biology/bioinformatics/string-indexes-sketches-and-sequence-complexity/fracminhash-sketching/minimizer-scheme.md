# Minimizers scheme

For `w ≥ 1` and an order `ord : (Fin k → α) → ℝ` on `k`-mers,
with `x` ranked first when `ord x ≤ ord y`, the minimizers scheme selects in a window `W` of
`w + k - 1` characters the start `minimizerPos ord W ∈ {0, …, w - 1}` of its leftmost smallest
`k`-mer.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", *Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.2 (minimizers scheme). https://doi.org/10.1093/bioinformatics/bty258
