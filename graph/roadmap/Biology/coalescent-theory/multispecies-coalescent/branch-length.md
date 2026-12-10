# Branch Length

The length `λ_b`, in coalescent units, of the branch of `T` named by the cluster `b`: the
length that `SpeciesTree` stores above an internal vertex, and `leafLength i` for the leaf branch
of the species `i`. (`SpeciesTree` records no leaf branch lengths, since with one lineage per
species nothing happens there; with several lineages per species coalescences happen on leaf
branches too.) The value on the root branch is not used.
