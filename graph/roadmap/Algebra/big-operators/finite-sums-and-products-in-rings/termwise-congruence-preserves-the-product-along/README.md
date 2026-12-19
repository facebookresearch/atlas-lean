# Termwise congruence preserves the product along a list

Let $A$ be a set, $L$ a finite list of its elements, $f,g:A\to\mathbb N$, and $n\in\mathbb N$. If $f(x)\equiv g(x)\pmod n$ for each entry $x$ of $L$, then the product of the $f$-values along $L$ is congruent modulo $n$ to the product of the $g$-values. Repetitions count each time. For $n=0$ congruence means equality, and the product along the empty list is $1$.

## Idea

For a list with more than one entry, remove the first and compare the two shorter products. Multiplying back by congruent first factors preserves the congruence; the pair of empty products starts the induction.

Source: Mathlib, [`Nat.ModEq.listProd_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/ModEq.lean#L33 "Nat.ModEq.listProd_map").

## Statements

- [Termwise congruence preserves the product along a list](statement.md)
