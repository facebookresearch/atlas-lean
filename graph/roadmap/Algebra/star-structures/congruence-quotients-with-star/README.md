# Congruence quotients with star

Let $R$ be a semiring and write $a^*$ for its additive, product-reversing involution. Suppose a relation $r$ on $R$ satisfies $r(a,b)\Rightarrow r(a^*,b^*)$ for all $a,b\in R$. In the quotient by the smallest semiring congruence containing $r$, write $[a]$ for the class of $a$. The operation $[a]^*=[a^*]$ is well-defined, involutive, additive and product-reversing.

## Idea

Stability of the relation removes dependence on the representative.

## Statements

- [Congruence quotients with star — definition](statement.md) (`RingQuot.starRing`)

## In Mathlib

- [A star-stable relation generates a star-stable multiplicative congruence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Congruence/Star.lean#L35 "conGen_star")
