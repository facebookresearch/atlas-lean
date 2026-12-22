# Fully faithful structure on a functor

For a functor $F:C\to D$, a fully faithful structure chooses for each arrow $h:F(X)\to F(Y)$ a preimage in $C(X,Y)$. The image of this preimage must equal $h$, and the preimage of $F(f)$ must equal $f$ for every arrow $f:X\to Y$.

## Idea

The two equations say that this choice is an inverse function on each hom-set, rather than just a choice of some lift.

## Statements

- [Fully faithful structure on a functor: definition](statement.md) (`CategoryTheory.Functor.FullyFaithful`)
