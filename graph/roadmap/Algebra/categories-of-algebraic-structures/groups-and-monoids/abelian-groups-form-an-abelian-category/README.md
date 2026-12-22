# Abelian groups form an abelian category

Fix a universe $u$. Abelian groups with carriers in $u$ and additive homomorphisms form an abelian category: homomorphisms between each fixed pair of groups form an abelian group under pointwise addition, and composition is additive in each variable. Finite biproducts, kernels and cokernels exist, every monomorphism is a kernel, and every epimorphism is a cokernel.

## Idea

For a subgroup inclusion, the quotient map has exactly that subgroup as kernel. Dually, a surjective homomorphism identifies its target with the quotient by its kernel.

## Statements

- [Abelian groups form an abelian category](statement.md) — `AddCommGrpCat.instAbelian`.

## In Mathlib

- [Pointwise addition of homomorphisms supplies the preadditive structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Grp/Preadditive.lean#L63 "AddCommGrpCat.instPreadditive")
