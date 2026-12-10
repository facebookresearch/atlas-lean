# Approximate reserves, arbitrary raw-regular laws

Let the laws `ν i` be regular probability
laws on `[0, ∞)` (atoms, unbounded supports and infinite means allowed, no monopoly price
assumed). For this comparator mechanism `(p, x)` (measurable allocations in `[0, 1]`, total
allocation at most `1`, integrable payments, and the assumed per-bidder upper bound `hupper`) and
each `ε > 0`, some `r ≥ 0` gives `∫ ∑ᵢ xᵢ ≤ 2 · eagerReserveRevenue (Measure.pi ν) r + ε`. The
statement does not expose the coordinates of `r` and asserts no single witness for a supremum over
mechanisms. The proof chooses, for a bidder whose revenue curve attains its supremum, the price at
its largest maximizing quantile, and for the others one common large reserve.
