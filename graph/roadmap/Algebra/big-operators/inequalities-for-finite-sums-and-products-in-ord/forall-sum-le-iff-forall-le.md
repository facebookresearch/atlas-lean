# Largest sums come from sets of largest terms

For a function `f` from `ι` to a linearly
ordered cancellative additive commutative monoid and a finite set `s`,
`∑_{i ∈ t} f i ≤ ∑_{i ∈ s} f i` for every finite set `t` with as many elements as `s` if and only
if `f j ≤ f i` for all `i ∈ s` and `j ∉ s`.

## Sources

- derived here: one direction is `sum_le_sum_of_forall_le_of_card_eq`; for the other, exchanging some `i ∈ s` for some `j ∉ s` with `f i < f j` would give a larger sum.
