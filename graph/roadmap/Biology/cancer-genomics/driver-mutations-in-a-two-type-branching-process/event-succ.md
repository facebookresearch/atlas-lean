# Event successors with `N` tracked types

A division at type `i` adds one type-`i` cell,
a death removes one (truncated subtraction), a mutation at type `i < N` adds one type-`(i + 1)`
cell, and a mutation at type `N` leaves the state unchanged.

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model, Eq. (1) (`(n) → (n)(n)`, `(n) → ⌀`, `(n) → (n)(n + 1)`).
