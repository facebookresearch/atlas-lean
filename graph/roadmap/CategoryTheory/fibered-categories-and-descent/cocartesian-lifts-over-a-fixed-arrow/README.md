# Cocartesian lifts over a fixed arrow

Let $p:E\to B$ be a functor and $f:R\to S$ an arrow of $B$. An arrow $u:a\to b$ of $E$ is cocartesian over $f$ if it lies over $f$ and every other arrow $v:a\to b'$ over that same $f$ factors uniquely as $v=wu$ with $w:b\to b'$ over the identity of $S$.

## Idea

Only comparisons inside the destination fibre enter this condition. Requiring a universal factorization for arrows over arbitrary composites with $f$ would be the stronger lifting condition.

## Statements

- [Cocartesian lifts over a fixed arrow](statement.md) — `CategoryTheory.Functor.IsCocartesian`.
