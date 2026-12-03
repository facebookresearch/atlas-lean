# Finite-dimensional linear isomorphisms are bounded

Between finite-dimensional K-normed spaces, every linear isomorphism is a Banach-space isomorphism. Hence nonzero spaces of the same finite dimension have finite d_BM.

## Proof sketch

Every finite-dimensional linear map is continuous; apply this to the map and its inverse. Bases give an algebraic isomorphism when dimensions agree.

## Depends on

- [Banach-space isomorphisms](banach-space-isomorphism.md)
- [Auerbach's theorem](../../auerbach-bases/exists-auerbach-basis.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/FiniteDimension.lean), LinearMap.continuous_of_finiteDimensional.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/FiniteDimension.lean), finite-dimensional norm-equivalence argument.
