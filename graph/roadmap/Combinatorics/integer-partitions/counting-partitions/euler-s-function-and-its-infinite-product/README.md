# Euler’s function and its infinite product

Let $R$ be a complete normed commutative ring with $\|1\|=1$, and let $x\in R$ satisfy $\|x\|<1$. Euler’s function, obtained by summing its pentagonal power series at $x$, equals $\prod_{n\ge0}(1-x^{n+1})$. The series has coefficient $(-1)^k$ at degree $k(3k-1)/2$ for $k\in\mathbb Z$ and zero at every other degree.

## Idea

The product groups contributions by factor, while the pentagonal expansion groups them by degree. After cancellation, most degrees disappear: the first surviving exponents are zero, one, two, five and seven.

## Statements

- [Euler’s product inside the open unit ball](euler-s-product-inside-the-open-unit-ball.md) (`eulerFunction_eq_tprod`)

## In Mathlib

- [`Pentagonal.tprod_one_sub_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Pentagonal/Ring.lean#L145 "Pentagonal.tprod_one_sub_pow") — In a Hausdorff topological commutative ring, write $p(j)=j(3j-1)/2$ for $j\in\mathbb Z$. This theorem equates $\prod_{n\ge0}(1-x^{n+1})$ directly with the paired sum $\sum_{k\ge0}(-1)^k\bigl(x^{p(-k)}-x^{p(k+1)}\bigr)$. It assumes $x^n\to0$, summability of the auxiliary series and convergence of the shifted product for every shift, summability of the paired series, and convergence of the remainder to zero.
