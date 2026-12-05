# The square Jacobian etale criterion

Let A be a commutative ring, let B=A[t_1,...,t_m]/(g_1,...,g_m), and suppose the determinant of the square Jacobian matrix dg_i/dt_j is a unit in B. Then B is an etale A-algebra.

## Proof sketch

For a map to C/J with J square-zero, choose lifts of its t_i. Their residual g_i values lie in J. The Jacobian determinant is a unit modulo J and hence in C. Correct the lifted t_i by the unique solution of the resulting linear system in J; the polynomial Taylor formula modulo J^2 proves existence and uniqueness of the lift. Formal etaleness plus the displayed finite presentation gives etaleness.

## Depends on

- [Etale algebras](etale-algebra.md)

## Proof depends on

- [Formal etaleness by unique square-zero lifting](formal-etale-square-zero-lifting.md)

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/StandardSmoothOfFree.lean), Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero 90–97; square submersive presentations with unit Jacobian.
- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Extension/Presentation/Submersive.lean), Jacobian determinant and invertibility criterion 119–163.
- Geisser–Levine, The K-theory of fields in characteristic p, Inventiones Mathematicae 139 (2000), 459–493 — [source edition](https://doi.org/10.1007/s002220050014), Proposition 7.2 coefficient equations, pp. 487–488, whose Jacobian is the identity.
