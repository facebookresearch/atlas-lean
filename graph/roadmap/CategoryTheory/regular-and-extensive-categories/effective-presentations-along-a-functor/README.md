# Effective presentations along a functor

For a functor $F:C\to D$, an effective presentation of $X$ in $D$ consists of an object $p$ in $C$ and an effective epimorphism $F(p)\to X$. Effective means that any map out of the source that agrees on every pair identified by this epimorphism descends uniquely to a map out of $X$.

## Idea

The presenting object comes from the source category. Its map need not be invertible: compatible arrows out of the presentation descend uniquely to $X$.

## Statements

- [Effective presentations along a functor: definition](statement.md) (`CategoryTheory.Functor.EffectivePresentation`)
