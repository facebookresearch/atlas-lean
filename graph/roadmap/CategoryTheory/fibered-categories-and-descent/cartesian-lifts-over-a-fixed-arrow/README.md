# Cartesian lifts over a fixed arrow

Let $p:E\to B$ be a functor. An arrow $u:a\to b$ is a cartesian lift of $f:R\to S$ in the fixed-base-arrow sense if it projects to $f$ and every other $v:a'\to b$ over the same $f$ factors as $u\circ h$ for a unique $h:a'\to a$ over the identity of $R$.

## Idea

The comparison arrow stays in one fibre. Strong cartesianness tests more general composites in the base, not only arrows over the same $f$.

## Statements

- [Cartesian lifts over a fixed arrow: definition](statement.md) (`CategoryTheory.Functor.IsCartesian`)

## In Mathlib

- [A morphism lying over a specified base arrow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/HomLift.lean#L52 "CategoryTheory.Functor.IsHomLift")
