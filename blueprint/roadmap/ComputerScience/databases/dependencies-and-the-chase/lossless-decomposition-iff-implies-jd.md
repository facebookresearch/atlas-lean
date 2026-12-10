# Lossless decompositions are implied join dependencies

For a finite attribute type `A`
with decidable equality, values `D` with decidable equality, a finite set `F` of functional
dependencies and a list `l` of schemes covering `A` (`(⟨l⟩ : JD A).IsOver Finset.univ`), the
decomposition into `l` is lossless for `F` with values in `D` if and only if `F` alone implies
the join dependency `⋈[l]` over `A`.
