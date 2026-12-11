# Copying along a permitted read and write preserves low equivalence

Suppose labels lie
in a finite lattice, the policy satisfies lattice-based access control in either write mode,
and one subject may read `src` and write `dst`. If two stores of arbitrary values on a type of
objects with decidable equality are low equivalent at level `ℓ`, then in each store copying
`src` into `dst` leaves the two stores low equivalent at `ℓ`.
