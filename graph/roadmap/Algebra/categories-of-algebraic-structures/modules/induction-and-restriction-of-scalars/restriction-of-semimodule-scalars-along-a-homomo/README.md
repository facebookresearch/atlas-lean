# Restriction of semimodule scalars along a homomorphism

Let $R,S$ be semirings, $f:S\to R$ a unital semiring homomorphism and $M$ a left $R$-semimodule. The same additive commutative monoid becomes a left $S$-semimodule: for $s\in S$ and $m\in M$ the new scalar product is $f(s)\cdot m$. Addition and zero are unchanged.

## Idea

The map of scalars goes in the direction opposite to the change of semimodule. To act by $s$ on an old vector one needs its image in $R$, not a preimage of an arbitrary element of $R$. The construction therefore needs neither injectivity nor surjectivity of $f$.

Source: Mathlib, [`Module.compHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/RingHom.lean#L57 "Module.compHom").

## Statements

- [Restriction of semimodule scalars along a homomorphism](statement.md)
