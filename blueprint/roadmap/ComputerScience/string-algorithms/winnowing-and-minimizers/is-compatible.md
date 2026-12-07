# Order compatible with a set of `k`-mers

An order `ord : (Fin k → α) → ℝ` is compatible
with a finite set `U` of `k`-mers when `ord x < ord y` for every `x ∈ U` and every `y ∉ U`.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", *Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.5 (a minimizers scheme is compatible with a universal set if every `k`-mer of the set compares less than any `k`-mer not in it). https://doi.org/10.1093/bioinformatics/bty258
