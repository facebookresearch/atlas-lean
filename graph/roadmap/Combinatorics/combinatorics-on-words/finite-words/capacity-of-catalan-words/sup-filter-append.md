# Sup filter append

For `v : Fin p → ℕ`, `u : Fin m → ℕ`, and a decidable predicate `P` on `Fin (p + m)`, the
filtered supremum of `Fin.append v u` is the join of the supremum of `v` over indices `a` with
`P (a.castAdd m)` and the supremum of `u` over indices `b` with `P (b.natAdd p)`.
