# Anticommutation of decomposable exterior products

For a commutative ring R and an R-module M, the exterior products of an i-tuple u and a j-tuple v satisfy iota_i(u) iota_j(v)=(−1)^(ij) iota_j(v) iota_i(u).

## Proof sketch

Move a degree-one exterior generator past a j-fold product by induction, using the alternating relation x y=−y x. Induct on i to move all i generators past the second product and multiply the signs. No division by 2 is used.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/ExteriorAlgebra/Basic.lean), ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm 408–415 and ι_mul_ιMulti_anticomm 396–406.
