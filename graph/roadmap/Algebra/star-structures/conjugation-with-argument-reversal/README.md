# Conjugation with argument reversal

Let $G$ be an additive group, let $R$ be a commutative semiring with an additive, product-reversing involution $r\mapsto r^*$, and let $f:G\to R$. Conjugation-negation sends $f$ to the function on $G$ whose value at $x$ is $f(-x)^*$.

## Idea

Applying conjugation-negation twice recovers the original function: negating the input twice restores its argument, and taking star twice restores its value.

## Statements

- [Conjugation with argument reversal — definition](statement.md) (`conjneg`)

## In Mathlib

- [Compare nonnegativity before and after conjugation-negation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Star/Conjneg.lean#L26 "conjneg_nonneg")
