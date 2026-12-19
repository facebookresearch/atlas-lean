# Floor division as an order adjunction

Let $A,B$ be partially ordered additive commutative monoids with an operation $a\mathbin{\bullet}c$ from $A\times B$ to $B$ satisfying $a\mathbin{\bullet}0=0$. Suppose they have a floor-division structure; write $b\mathbin{\lfloor/\rfloor}a$ for division of a value $b\in B$ by a scalar $a\in A$ rounded down. For $a>0$ and $b,c\in B$, one has $c\le b\mathbin{\lfloor/\rfloor}a$ if and only if $a\mathbin{\bullet}c\le b$.

## Idea

For fixed positive scalar $a$, the rounded quotient is the greatest value $c$ satisfying $a\mathbin{\cdot}c\le b$.

## Statements

- [Floor division as an order adjunction](statement.md) — `le_floorDiv_iff_smul_le`.
