# Unconditional finite-dimensional decompositions

An FDD is unconditional if for every x the component series sum_n D_nx converges to x as the net of finite subsets of N. Equivalently its finite suppression projections $sum_{n∈A}D_n$ have a common norm bound, in the Banach setting.

## Construction

Uniform boundedness gives the suppression bound from unconditional convergence. Conversely approximate x by a finite prefix; suppression boundedness controls arbitrary finite tail sums and proves convergence of the finite-subset net.

## Depends on

- [The finite-dimensional decomposition projection model](bounded-fdd-projection-model.md)

## Sources

- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Theorem1.1 and FDD definition, printed p82.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean), unconditional projection-bound argument as the one-dimensional model.
