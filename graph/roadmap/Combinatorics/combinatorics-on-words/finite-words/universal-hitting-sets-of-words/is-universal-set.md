# Universal set of words

For a window size `w` and a finite set `U` of words of length `k`,
`U` is universal when every word `s` of length `w + k - 1` has a factor of length `k` in `U`:
there is a start `x` with `x + k ≤ w + k - 1` and `factorAt s k x _ ∈ U`. For `w ≥ 1` the starts
are `0, …, w - 1`. The length `w + k - 1` uses truncated subtraction of natural numbers.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", *Bioinformatics* 34(13) (2018) i13–i22, Section 2.1.5 (universal sets: every string of length `k + w − 1` contains a substring of length `k` from the set). https://doi.org/10.1093/bioinformatics/bty258
