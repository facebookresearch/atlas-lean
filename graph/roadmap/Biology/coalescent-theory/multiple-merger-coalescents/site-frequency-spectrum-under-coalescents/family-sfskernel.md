# Family SFSKernel

The **site frequency spectrum under infinite-sites mutation at rate `μ`**, given the steps
`ω` driving the Λ-coalescent of `n` genes: independent Poisson counts `SFS_{n,b}` with means
`μ * (familyLength Λ n b ω).toNNReal` for the family sizes `b < n` (`branchMutationKernel`, with
the branches that subtend `b` genes as one branch class of length `ℓ_{n,b}`), recorded as a
sequence `N : ℕ → ℕ` with `N b = SFS_{n,b}`, and `N b = 0` for `b ≥ n`. When mutations fall on the
tree as a Poisson process of rate `μ` per unit branch length and each is carried by the genes its
branch subtends, `N b` is the number of mutations carried by exactly `b` genes: the branches of
different sizes are disjoint parts of the tree, so these numbers are independent Poisson counts
with means `μ ℓ_{n,b}` given the tree (the reading of the model, not proved here). An infinite
length (`ENNReal.toNNReal` reads it as `0`) receives no mutation; the lengths are finite almost
surely when the holding times are.
