# The additive identification for restricted scalars carries the induced action

Let $R$ be a commutative semiring, $S$ an $R$-algebra with structure map $i:R\to S$, and $M$ a left $S$-semimodule. Write $M_R$ for the copy used to restrict scalars to $R$ and $e:M_R\to M$ for the additive equivalence that forgets this copy. For $r\in R$ and $x\in M_R$, one has $e(r\cdot x)=i(r)\cdot e(x)$.

## Idea

The two dots need not denote the same operation: their scalars even lie in different semirings. The map $e$ compares their results after the structure map has converted an $R$-scalar into an $S$-scalar.

Source: Mathlib, [`RestrictScalars.addEquiv_map_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/RestrictScalars.lean#L172 "RestrictScalars.addEquiv_map_smul").

## Statements

- [The additive identification for restricted scalars carries the induced action](statement.md)
