# Postcomposition and pullback on restricted slices

Let $P,Q$ be arrow properties on a category. Assume $P$ is composition-stable, $Q$ contains identities and is composition-stable and stable under base change, and $Q$ has the following cancellation property: if $v$ and $v\circ u$ lie in $Q$, then $u$ lies in $Q$. Let $f:X\to Y$ satisfy both properties. Suppose $P$-arrows admit pullbacks along $f$ and those pullbacks remain in $P$. On slices whose objects are $P$-arrows and whose morphisms have underlying arrows in $Q$, postcomposition by $f$ is left adjoint to pullback along $f$.

## Idea

The usual pullback correspondence restricts only if its two directions still give admissible arrows. These hypotheses ensure it does not leave the smaller slices.

## Statements

- [Postcomposition and pullback on restricted slices](statement.md) (`CategoryTheory.MorphismProperty.Over.mapPullbackAdj`)
