# Binary losslessness agrees with `LosslessJoin`

For a finite attribute type `A` with
decidable equality, values `D` with decidable equality, a finite set `F` of functional
dependencies and schemes `R₁`, `R₂` with `R₁ ∪ R₂ = Finset.univ`, the decomposition into the
list `[R₁, R₂]` is lossless for `F` with values in `D` if and only if the binary decomposition
is lossless in the sense of `LosslessJoin`.
