# Likelihood of an observed read data set

For a read length `L`, a sequence `s` and a list
`R` of words, `readLikelihood L s R = ∏_{r ∈ R} (kmers L s).count r / (|s| + 1 - L)`, the product
taken over the entries of `R` in order, where `(kmers L s).count r` is the number of starting
positions `t` with `t + L ≤ |s|` at which `(s.drop t).take L = r`, and `|s| + 1 - L` is the
natural-number difference, cast to `ℝ`, with `x / 0 = 0`.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Problem statement", where `N` noiseless reads of a fixed length `L` are drawn uniformly and independently from the sequence, and Section "Lower bounds", subsection "Ukkonen's condition", which compares the likelihood of observing the reads under two sequences.
