# A submodule with restricted scalars in a tower

Let $S,R$ be semirings, and let $M$ be an additive commutative monoid with left semimodule structures over both. Suppose $S$ acts on $R$ and $(s\cdot r)\cdot m=s\cdot(r\cdot m)$ for every $s,r,m$. An $R$-submodule $V$ of $M$ then gives an $S$-submodule with exactly the same elements, zero and addition, using the $S$-action already given on $M$.

## Idea

To check closure, insert $1_R$ into the tower law: $s\cdot v=(s\cdot1_R)\cdot v$. The right side uses an $R$-scalar, so closure of the original submodule is enough.

Source: Mathlib, [`Submodule.restrictScalars`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/RestrictScalars.lean#L33 "Submodule.restrictScalars").

## Statements

- [A submodule with restricted scalars in a tower](statement.md)
