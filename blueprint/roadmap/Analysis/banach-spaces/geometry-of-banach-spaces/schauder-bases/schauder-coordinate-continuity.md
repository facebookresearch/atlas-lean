# Schauder coordinates are continuous

In a real or complex Banach space, a sequence giving unique convergent scalar expansions has continuous linear coordinate functionals. It therefore determines the continuous-coordinate Schauder model.

## Proof sketch

The coefficient space and E are Banach, and summation is a bounded bijection. The bounded inverse theorem makes $T^{-1}$ continuous. Compose it with the bounded coefficient evaluations; uniqueness gives biorthogonality and reconstruction.

## Depends on

- [The basis summation map is a bounded bijection](coefficient-space/basis-summation-bounded-bijection.md)
- [The continuous-coordinate Schauder model](schauder-coordinate-model.md)

## Proof depends on

- [Completeness of the coefficient space](coefficient-space/convergent-coefficient-space-complete.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Banach.lean), LinearEquiv.toContinuousLinearEquivOfContinuous and bounded inverse theorem.
- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Real/complex Schauder definition, printed p81.
