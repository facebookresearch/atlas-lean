# Right multiplication preserves bounded suprema

Let $G$ be a group with a conditionally complete lattice order (nonempty sets bounded above have suprema and nonempty sets bounded below have infima). Assume right multiplication by each element is monotone. For a nonempty index type $I$, a family $f:I\to G$ with a common upper bound, and $a\in G$, one has $(\sup_{i\in I} f(i))a=\sup_{i\in I}(f(i)a)$.

## Idea

An upper bound for the translated family can be multiplied on the right by $a^{-1}$ to give an upper bound for the original family.

## Statements

- [Right multiplication preserves bounded suprema](statement.md) — `ciSup_mul`.

## In Mathlib

- [Multiplication of all partial suprema by a fixed factor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/PartialSups.lean#L27 "partialSups_mul_const")
