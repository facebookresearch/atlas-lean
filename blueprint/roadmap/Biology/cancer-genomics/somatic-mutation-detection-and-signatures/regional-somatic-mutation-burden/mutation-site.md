# Mutated bases in genomic order

`mutationSite X k ω` is the `k`-th base `s` (counted from
`0`) with `X s ω = true`, so that `mutationSite X 0 ω < mutationSite X 1 ω < ⋯` are the mutated
bases in order when infinitely many bases are mutated; otherwise `Nat.nth` returns `0` past the
last one.

## Sources

- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley (1968), §VI.8; S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*, Cell 149 (2012), 979–993, PMC3414841, Figure 3.
