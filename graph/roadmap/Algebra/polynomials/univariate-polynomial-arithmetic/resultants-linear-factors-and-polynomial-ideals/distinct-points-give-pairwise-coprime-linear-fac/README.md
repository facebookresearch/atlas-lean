# Distinct points give pairwise coprime linear factors

Let $K$ be a field, $I$ a set, and $s:I\to K$ injective. Write $X$ for the indeterminate in $K[X]$. The linear factors $X-s(i)$ are pairwise coprime: for any distinct $i,j\in I$, there exist $A,B\in K[X]$ such that $A\cdot(X-s(i))+B\cdot(X-s(j))=1$ in $K[X]$. No finiteness of $I$ is required.

## Idea

Subtract two of the factors: the variables cancel and leave a nonzero constant because the labels have different images. That constant is invertible, so rescaling the subtraction produces a combination equal to one.

Source: Mathlib, [`Polynomial.pairwise_coprime_X_sub_C`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RingDivision.lean#L302 "Polynomial.pairwise_coprime_X_sub_C").

## Statements

- [Distinct points give pairwise coprime linear factors](statement.md)
