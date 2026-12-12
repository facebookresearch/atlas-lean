# Is Relaxation Solution

A solution of the MAX-DICUT vector relaxation (P″): maximize `vectorObjective w`
over the unit families `u : Option V → E` in the same space `E`, including the reference
`v none`. The vertex type is finite and
nonnegative weights are indexed by ordered pairs; zero weights encode absent arcs.
For the finite-dimensional program one may take `E = EuclideanSpace ℝ (Fin m)` with
`Fintype.card (Option V) ≤ m`.

## Sources

- M. X. Goemans and D. P. Williamson, "Improved approximation algorithms for maximum cut and satisfiability problems using semidefinite programming", *Journal of the ACM* 42(6) (1995), 1115–1145, §7.3, program (P″).
