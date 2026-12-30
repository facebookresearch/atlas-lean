# Geom Fibre H0 Finrank

The rank over `k` (`Module.finrank`) of the global sections of `L` on the
fibre of `f` over `sk : S →+* k`, that is, of the pullback of `L` to
`A ×_S Spec k`.  The definition takes any commutative ring `k`.  The case
`k` a field is the dimension of the global sections on that fibre, the
setting of the source; geometric fibres are the special case `k` an
algebraically closed field, which is how
`CanonicalPolarizationData.positiveRank` uses it.  It is `Module.finrank`,
so it is `0` when the rank is infinite: for a field `k` a positive value
says that the sections are finite-dimensional and nonzero.
