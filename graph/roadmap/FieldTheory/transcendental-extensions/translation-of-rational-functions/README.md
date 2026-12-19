# Translation of rational functions

Let $R$ be a commutative integral domain and $r\in R$. Translation at $r$ is the $R$-algebra endomorphism of the fraction field of $R[X]$ induced by the polynomial substitution $X\mapsto X+r$.

## Idea

The output is another rational function in the translated variable, rather than a sequence of coefficients.

## Statements

- [The Taylor shift on polynomial fractions](translated-variable.md) — `RatFunc.laurent`.

## In Mathlib

- [Effect of translation on the indeterminate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Laurent.lean#L91 "RatFunc.laurent_X")
- [Injectivity of translation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Laurent.lean#L105 "RatFunc.laurent_injective")
