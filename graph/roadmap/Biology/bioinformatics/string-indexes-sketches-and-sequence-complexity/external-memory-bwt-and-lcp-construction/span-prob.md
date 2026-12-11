# Bernoulli covering probability of an insert of given length

For a haploid genome length
`G`, a minimum admissible insert length `m`, a zygosity `z` and an insert length `l`,
`spanProb G m z l = max (l - m) 0 / coverDenominator G z`: for `l ≥ m` this is `(l - m) / G`
(homozygous) or `(l - m) / (2G)` (heterozygous), and for `l < m` it is `0`.

## Sources

- M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Lemma 2, Eq. (4).
