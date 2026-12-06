# Transition Matrix doubling Map apply

For an even number `n+1 = 2*k` of cells, source cell `i` has two consecutive destinations
with transition probability `1/2`. Set `a` to `j.val` on the first branch (`i.val < k`),
and to `j.val + (n+1)` on the second branch (`k ≤ i.val`), using the total number of cells
as the shift. The entry is `1/2` exactly when `a` is `2*i.val` or `2*i.val+1`, and zero
otherwise.
