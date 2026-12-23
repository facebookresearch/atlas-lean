# Concrete von Neumann algebras

For a complex Hilbert space $H$, a concrete von Neumann algebra on $H$ is a unital complex star subalgebra of the continuous linear endomorphisms of $H$ whose underlying set equals its double commutant. The commutant is taken among all such endomorphisms. The commutant consists of bounded operators commuting with every element of the given algebra; its commutant is the double commutant. The involution on operators is the Hilbert-space adjoint.

## Idea

On $ℂ^2$ the commutant of the scalar matrices is the full matrix algebra. Its commutant consists precisely of scalar matrices, so the scalars give a concrete example.

## Statements

- [A star subalgebra equal to its double commutant](a-star-subalgebra-equal-to-its-double-commutant.md) (`VonNeumannAlgebra`)
- [Von Neumann factors and factor states](factor-states.md)

## In Mathlib

- [`Algebra.IsCentral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Central/Defs.lean#L66 "Algebra.IsCentral") — the scalar-center condition for an algebra over a commutative semiring.
