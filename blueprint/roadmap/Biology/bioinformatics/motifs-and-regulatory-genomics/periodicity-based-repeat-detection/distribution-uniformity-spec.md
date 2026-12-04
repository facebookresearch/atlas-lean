# Properties of the distribution uniformity of congruence-derivative matrices

Let
`s : Fin n → Fin 4` be a DNA sequence and `p ≥ 1` a period, and let `f_{α,j}` be the entries of
the CD matrix `cdMatrix s p` (see `distributionUniformity` for the definitions and the indexing).

* The `4p` entries sum to `n`, their mean `sampleMean` is `n / (4p)`, and `DU(p)` is `4p` times
  their variance `sampleVar`, the mean of their squared deviations from their mean. So
  `DU(p) ≥ 0`, with `DU(p) = 0` exactly when every entry equals `n / (4p)`.
* A consensus repeat unit exists. For every word `d : Fin p → Fin 4` and column `j`, the entries
  `f_{α,j}` with `α ≠ d j` add up to the number of positions `k` with `k % p = j` and
  `s k ≠ d j`, the mismatches of column `j` against `d`. If `d` is a consensus repeat unit, `PR(p)`
  is the number of positions `k` that carry the letter `d j` of their column `j = k % p`, divided
  by `n`.
* If `p ∣ n`, every column sums to `n / p`. If moreover `n ≥ 1`, then `NDU(p) ≤ (3/4) CP(p)`, and
  the following are equivalent: `NDU(p) = (3/4) CP(p)`; every column is concentrated on a single
  nucleotide, that is, has at most one nonzero entry; `s` is a perfect tandem repeat of a unit
  `w : Fin p → Fin 4`, that is, `s k = w j` whenever `k % p = j`; and `PR(p) = 1`.

## Sources

- C. Yin, "Identification of repeats in DNA sequences using nucleotide distribution uniformity", arXiv:1608.00567 (2016), Section 2: the text before Definition 2.2, Eqs. (2) and (4) and the text after Eq. (4), Eq. (8), the discussion of Fig. 1, and Definitions 2.5 and 2.6; published in J. Theor. Biol. 412 (2017) 138–145, doi:10.1016/j.jtbi.2016.10.013, cited here with the arXiv version's numbering. The source gives the total and the mean of the entries, introduces `DU(p)` through their variance, reads the entries off the consensus as mismatches, and defines `PR(p)` as the fraction of positions that match the consensus. Of the other claims it gives only special cases: `DU(p) = 0` when every entry equals `n / (4p)`, and, for a perfect tandem repeat, columns that each hold `n / p` copies of one nucleotide and `NDU(p) = (3/4) CP(p)`. It also states the range `[0, 3n²/(4p)]` of `DU(p)` for every sequence, which needs `p ∣ n`: for `AAA` and `p = 2`, `DU(2) = 31/8 > 27/8`. The converses and the equivalence with `PR(p) = 1` are not in the source.
