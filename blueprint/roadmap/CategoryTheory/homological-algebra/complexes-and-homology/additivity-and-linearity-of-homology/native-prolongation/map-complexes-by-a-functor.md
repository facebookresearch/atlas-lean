# Mapping a complex through a zero-preserving functor

For categories with zero morphisms and a zero-preserving functor $F:C\to D$, the native prolongation sends a complex $K$ to the same-shape complex with objects $F(K_i)$ and differential $F(d_{ij})$. It sends a complex map componentwise through $F$.

## Sources

- [Checked native definition and complete guards](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Additive.lean#L102), `CategoryTheory.Functor.mapHomologicalComplex`.
