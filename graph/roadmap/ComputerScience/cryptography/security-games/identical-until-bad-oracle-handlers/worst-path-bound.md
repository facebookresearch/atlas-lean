# Worst Path Bound

Fix the initial state `s₀`. Take the supremum of the sums of `δ` at the pre-query states
of all supported paths from `s₀` of at most `q` queries for which every pre-query state is
good. The final state may be bad, and the supremum is taken in the extended nonnegative reals.
