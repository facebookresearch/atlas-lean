# Closure of an object class under subobjects

Let $P$ be a property of objects of a category $C$. It is closed under subobjects if, for every monomorphism $i:X\to Y$ in $C$, $P(Y)$ implies $P(X)$. Here $i$ is monic when postcomposition with $i$ is injective on arrows from each fixed object.

## Idea

The criterion uses every monomorphism into the object; it does not require choosing one representative of each subobject.

## Statements

- [Membership descends along monomorphisms](definition.md) (`CategoryTheory.ObjectProperty.IsClosedUnderSubobjects`)
