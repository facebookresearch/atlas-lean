# Dyn Tab3 Inv

The insert-and-delete dynamic-table invariant on
`(n, l) : ℕ × ℕ`: if `l = 0` then `n = 0`, and otherwise
`n ≤ l ∧ l ≤ 4 * n`. This is the cited formalization's invariant,
stronger than a bare `n ≤ l` clause.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Dyn_Tab3`.)
