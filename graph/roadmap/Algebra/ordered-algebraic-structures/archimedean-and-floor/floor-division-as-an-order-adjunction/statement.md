# Floor division as an order adjunction

Let $A,B$ be partially ordered additive commutative monoids with an operation $a\mathbin{\bullet}c$ from $A\times B$ to $B$ satisfying $a\mathbin{\bullet}0=0$. Suppose they have a floor-division structure; write $b\mathbin{\lfloor/\rfloor}a$ for division of a value $b\in B$ by a scalar $a\in A$ rounded down. For $a>0$ and $b,c\in B$, one has $c\le b\mathbin{\lfloor/\rfloor}a$ if and only if $a\mathbin{\bullet}c\le b$.

Source: Mathlib, [`le_floorDiv_iff_smul_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Floor/Div.lean#L97 "le_floorDiv_iff_smul_le").
