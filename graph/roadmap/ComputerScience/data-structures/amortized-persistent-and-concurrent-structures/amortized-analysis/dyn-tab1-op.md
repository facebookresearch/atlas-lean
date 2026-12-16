# Dyn Tab1 Op

The operations of the insert-only dynamic table: `empty`, whose
arity-matching execution is the empty table `(0, 0)`, and `ins`,
which inserts one element. Table states are pairs `(n, l)` of
occupied and allocated cells.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Dyn_Tab1`.)
