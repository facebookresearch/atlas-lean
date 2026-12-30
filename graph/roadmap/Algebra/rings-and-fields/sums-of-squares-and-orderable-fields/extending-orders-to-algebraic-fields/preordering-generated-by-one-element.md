# Adjoining one element to a preordering

Let $K$ be a field. Here a *preordering* is a subset of $K$ that contains every square and is closed under addition and multiplication. It is *proper* if it excludes $-1$.

For any preordering $P$ of $K$ and any $d\in K$, the set

$$
P+dP=\{s+dt:s,t\in P\}
$$

is the least preordering of $K$ containing $P$ and $d$. In particular, $P+dP=P$ if $d\in P$. Even if $P$ is proper, the enlarged preordering need not be proper: taking $d=-1$ puts $-1$ in it.

## Depends on

- [Field](../../field.md)
- [Proper preordering of a commutative ring](../../../ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/proper-preordering.md), for the extra condition $-1\notin P$.

## Proof depends on

- [Field](../../field.md), for commutativity and distributivity in the product of two elements of $P+dP$.

## Sources

Markus Schweighofer, *Real Algebraic Geometry, Positivity and Convexity*, Lemma 1.2.8, for the notation $P+dP$ (not read; unverified). The description of the least preordering is derived here.
