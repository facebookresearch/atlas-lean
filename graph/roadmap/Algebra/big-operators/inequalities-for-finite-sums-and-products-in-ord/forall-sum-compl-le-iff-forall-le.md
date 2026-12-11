# Smallest remainders come from discarding the smallest terms

For a finite type `ι`, a
function `f` from `ι` to a linearly ordered cancellative additive commutative monoid and a set
`s ⊆ ι`, `∑_{i ∉ s} f i ≤ ∑_{i ∉ t} f i` for every set `t ⊆ ι` with as many elements as `s` if
and only if `f j ≤ f i` for all `i ∈ s` and `j ∉ s`.

## Sources

- derived here: comparing the sums over `sᶜ` and `tᶜ` is comparing those over `t \ s` and `s \ t`, as for the sums over `t` and `s` in `forall_sum_le_iff_forall_le`.
