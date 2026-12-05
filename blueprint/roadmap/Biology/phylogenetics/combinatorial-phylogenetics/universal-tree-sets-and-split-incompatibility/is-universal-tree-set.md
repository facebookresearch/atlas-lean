# Is Universal Tree Set

A family of `k` unrooted binary phylogenetic trees on `n` taxa is a **universal tree
set** when every split of the taxon set — every `A` with both sides `A` and `Aᶜ`
nonempty — is displayed by some tree, that is, when either side `A` or `Aᶜ` lies in its
edge splits. Quantifying up to complement makes display correct whichever side of each
edge `edgeSplits` stores; the library in fact stores both sides of every edge (see the
`edgeSplits` documentation, `compl_edgeSide` and `splitSet_eq_edgeSplits`).
