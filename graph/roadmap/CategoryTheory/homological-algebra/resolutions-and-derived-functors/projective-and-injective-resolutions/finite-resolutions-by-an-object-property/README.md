# Finite resolutions by an object property

Let $C$ be a category with zero morphisms and $P$ a property of its objects. At length zero, a $P$-resolution of $X$ requires $P(X)$. At length $n+1$ the witness is an exact short complex $K\to E\to X$ in which the first arrow is monic and the second epic, together with $P(E)$ and a length-$n$ resolution of $K$. These are the two generating cases.

## Idea

Peeling off the last term leaves its kernel as the next object to resolve. The length counts how many times this step is made before reaching the class itself.

## Statements

- [Finite resolutions by an object property](statement.md) (`CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength`)
