# Fibred functors

A functor $p:E\to B$ is fibred if every arrow $f:R\to p(b)$ has a cartesian lift ending at $b$, for every object $b$ of $E$, and every composite of cartesian lifts is cartesian over the corresponding composite in $B$. Here cartesianness compares lifts of the same base arrow with the same target by unique factorisation through an arrow over the identity of the source of the base arrow.

## Idea

For families of sets over a base set, a change of base reindexes a family. Reindexing first along one function and then another gives a cartesian lift over their composite.

## Statements

- [Fibred functors: definition](statement.md) (`CategoryTheory.Functor.IsFibered`)

## In Mathlib

- [The projection of the Grothendieck construction of a contravariant category-valued pseudofunctor is fibred](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Grothendieck.lean#L76 "CategoryTheory.Pseudofunctor.CoGrothendieck.instIsFiberedForget")
