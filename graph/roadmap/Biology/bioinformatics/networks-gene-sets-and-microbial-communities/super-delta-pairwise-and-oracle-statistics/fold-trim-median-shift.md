# Fold Trim Median shift

For a gene type with decidable equality, any target `i`, panel, trim count `d`, arrays
`A,B`, and sample shifts `a,b`, applying `foldTrimMedian d` to the scores for `A+a,B+b`
gives the same option as applying it to the scores for `A,B`, including `none`.
