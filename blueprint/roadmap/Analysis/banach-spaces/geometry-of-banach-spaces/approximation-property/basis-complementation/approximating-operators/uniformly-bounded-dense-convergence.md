# Bounded convergence on a dense set extends to the space

If $\sup_n\|U_n\|\le C$ and $U_nx\to x$ on a dense subset of a normed space, then $U_nx\to x$ for every point.

## Proof sketch

For a nearby dense point $y$, use $\|U_nx-x\|\le(C+1)\|x-y\|+\|U_ny-y\|$, and choose $y$ before the eventual index.

## Depends on

- [Bounded linear operators between normed spaces](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Sources

- Carl de Boor, [course text for Math/CS 717](https://pages.cs.wisc.edu/~deboor/717/book/5.pdf), Chapter V, Bounded Pointwise Convergence Theorem, pp. 84–85 (apply with the limiting operator equal to the identity).
