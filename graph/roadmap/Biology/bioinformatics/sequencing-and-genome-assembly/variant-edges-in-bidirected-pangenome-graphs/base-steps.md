# Base-pair steps of a haplotype prefix

For a haplotype `h`, label lengths `len` and a
node index `b`, the steps of the prefix `h_b` are the base pairs of `h 0, …, h b` after the first
one, each recorded with its oriented node and whether it is the first base pair of its node:
`len (h 0) - 1` steps `(h 0, false)`, then for each `i = 1, …, b` the step `(h i, true)` followed
by `len (h i) - 1` steps `(h i, false)`.

## Sources

- Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2 (recombination between each pair of consecutive base pairs) and Section 2.3 (the prefix $h_b$ ending with node $b$).
