# The basis summation map is a bounded bijection

For unique convergent expansions in E, T:A_e→E, T(a)=sum_n a_ne_n, is linear, bijective, and bounded with ||T||≤1.

## Proof sketch

Limits commute with addition/scalars, and the norm of the limit is at most the supremum of prefix norms. Existence of expansions gives surjectivity; uniqueness gives injectivity.

## Depends on

- [The space of convergent basis coefficients](convergent-coefficient-space.md)

## Sources

- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Unique expansion definition, printed p81.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Basic.lean), bounded linear maps.
