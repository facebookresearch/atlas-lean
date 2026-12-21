# Functors preserving monomorphisms

Let $F:C\to D$ be a functor. A monomorphism is an arrow $m$ for which $m\circ g=m\circ h$ implies $g=h$ for parallel arrows into its source. The functor preserves monomorphisms if $F(m)$ is a monomorphism in $D$ for every monomorphism $m$ in $C$.

## Idea

Cancellation in the target is tested against all competing arrows there, including ones outside the image of the functor. This is why functoriality alone does not give preservation.

## Statements

- [Functors preserving monomorphisms](statement.md) (`CategoryTheory.Functor.PreservesMonomorphisms`)
