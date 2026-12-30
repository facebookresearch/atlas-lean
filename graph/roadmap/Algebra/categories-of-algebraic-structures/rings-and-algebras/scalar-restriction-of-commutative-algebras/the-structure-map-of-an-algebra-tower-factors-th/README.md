# The structure map of an algebra tower factors through its middle semiring

Let $R,S$ be commutative semirings and $A$ a semiring. Give $S$ an $R$-algebra structure and $A$ algebra structures over $S$ and $R$. Assume the actions agree in a tower: $(r\cdot s)\cdot a=r\cdot(s\cdot a)$ for $r\in R$, $s\in S$, $a\in A$. The structure homomorphism from $R$ to $A$ equals the composite of the structure homomorphisms $R\to S\to A$.

## Idea

An algebra’s structure map sends a scalar to its action on one. Applying the tower identity with both $s$ and $a$ equal to their respective units turns an equality of actions into the stated equality of homomorphisms.

Source: Mathlib, [`IsScalarTower.algebraMap_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Tower.lean#L126 "IsScalarTower.algebraMap_eq").

## Statements

- [The structure map of an algebra tower factors through its middle semiring](statement.md)
