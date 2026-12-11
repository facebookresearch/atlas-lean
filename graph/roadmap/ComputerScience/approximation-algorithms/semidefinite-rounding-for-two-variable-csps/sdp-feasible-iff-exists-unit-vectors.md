# Sdp Feasible iff exists unit vectors

For a finite index type `ι` and `m ≥ Fintype.card ι`, a real matrix `Y` is positive
semidefinite with unit diagonal if and only if `Y` is the Gram matrix of a family of unit
vectors in `ℝ^m`. Goemans and Williamson use the number of indices as the dimension
(§2, p. 1120); larger dimensions allow zero padding. For MAX-2SAT the index type is
`Option (Fin n)`, so there are `n + 1` indices including the reference.
