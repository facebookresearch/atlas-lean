# Inclusion maps in the system of finitely generated submodules

Let $R$ be a semiring, $M$ a left $R$-semimodule, and $N_1\subseteq N_2$ finitely generated submodules. The transition map for this inclusion is the $R$-linear map $N_1\to N_2$ sending each element to the same element of $M$, now regarded as lying in $N_2$. Here finitely generated means spanned by a finite set of vectors.

## Idea

Finite calculations can be compared in one larger finitely generated submodule: take the span of the union of the two finite sets of generators. Inclusion maps change the space in which a vector is recorded without changing the vector being compared.

Source: Mathlib, [`Module.fgSystem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Colimit/Finiteness.lean#L31 "Module.fgSystem").

## Statements

- [Inclusion maps in the system of finitely generated submodules](statement.md)
- [The direct-limit semimodule built from a direct sum](the-direct-limit-semimodule-built-from-a-direct.md) — This gives the quotient construction into which the transition maps identify elements.

## In Mathlib

- [`Submodule.FG.exists_rTensor_fg_inclusion_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Colimit/TensorProduct.lean#L29 "Submodule.FG.exists_rTensor_fg_inclusion_eq") — The one-stage form of equality after enlarging the stage: both tensors start in the same finitely generated submodule.
