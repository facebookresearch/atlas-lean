# Descent of an arrow property by base change

Let $P,Q$ be properties of arrows of a category. The property $P$ descends along $Q$ if the following holds for every pullback square: given $g:Y\to Z$ and $f:X\to Z$ with $Q(f)$, if the projection $X\times_Z Y\to X$ has $P$, then $g$ has $P$.

## Idea

This tests a property downstairs after base change. Preservation by base change would give the reverse implication, which is not part of descent.

## Statements

- [Descent of an arrow property by base change: definition](statement.md) (`CategoryTheory.MorphismProperty.DescendsAlong`)
