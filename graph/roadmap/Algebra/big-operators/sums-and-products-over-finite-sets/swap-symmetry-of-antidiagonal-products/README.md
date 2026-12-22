# Swap symmetry of antidiagonal products

Let $M$ be a commutative monoid and $f:\mathbb N\times\mathbb N\to M$ a function on all ordered pairs of natural numbers. For any $n\in\mathbb N$, its antidiagonal consists of the pairs $(i,j)$ with $i+j=n$. The product of $f(j,i)$ over this finite set equals the product of $f(i,j)$ over the same set. For $n=0$ the only pair is $(0,0)$, so both products consist of the single factor $f(0,0)$.

## Idea

Swapping the coordinates is its own inverse. The order of the factors may change, but each index occurs exactly once.

## Statements

- [Swap symmetry of antidiagonal products](statement.md) — `Finset.Nat.prod_antidiagonal_swap`.
