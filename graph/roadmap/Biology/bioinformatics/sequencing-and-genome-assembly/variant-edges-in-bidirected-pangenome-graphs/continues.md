# Copying continues

At the first base pair of a node (`true`), copying continues from the
position `o` to the position `o'` when `o'` is the next position `(p, k + 1)` on the same path as
`o = (p, k)`; inside a node (`false`), when `o' = o`.

## Sources

- Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 (a mosaic is a concatenation of subsequences of the haplotype sequences; a base pair either stays on its haplotype or recombines).
