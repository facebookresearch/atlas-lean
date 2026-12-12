# Restricted Coeff

Wu's **restricted coalescent coefficient** `C₂(g, b, n)` (2016, Section 3.2), defined by the
recurrence of his eqs. (8)–(9) over the nodes of the gene tree `g`. The counts `n` are a function
on all sets of species: on the branches of `T` (its clusters) they are the numbers of
coalescences, and they must vanish on the other sets, as `coalCounts` does. For such `n`, the
coefficient is the sum of `∏_x ∏_{y ∈ C_x(h)} 1 / n_y(h)` over the histories of `g` whose root
sits on the branch `b` and with `n x` coalescences on each branch `x`; for `n` nonzero on a set
that is not a branch it is `0` (`restrictedCoeff_eq_sum`,
`restrictedCoeff_eq_zero_of_notMem_clusters`). A sampled lineage contributes `1` at
the bottom of the leaf branch of its species, with no coalescence. At a coalescence on a branch
`b` of `T` with `n b ≥ 1`, the counts `n'` of `n` less this coalescence are split as
`n₁ + (n' - n₁)` with `n₁ ≤ n'` between the two subtrees, whose roots sit on branches `b₁, b₂`
on or below `b`, and the sum of the products of their coefficients is divided by
`n b = n_x(h)`.
