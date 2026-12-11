# Lossless decomposition into finitely many schemes

For a finite attribute type `A` with
decidable equality, a type `D` of values with decidable equality, a finite set `F` of functional
dependencies and a list `l` of schemes, the decomposition of the schema `A` into `l` is lossless
for `F` with values in `D` when every finite relation `r` over `A` with values in `D` that
satisfies `F` on `A` (`SatisfiesOn F Finset.univ r`) is the natural join of its projections onto
the schemes of `l`. The definition does not require `l` to cover `A`;
`losslessDecomposition_iff_impliesJD` does.
