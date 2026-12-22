# Summation by parts

Let $f$ be a sequence in a ring and $g$ a sequence in a left module over it, with scalar multiplication denoted by $\bullet$. Write $G(k)=\sum_{i<k}g(i)$. For each natural number $n$, $\sum_{i<n}f(i)\bullet g(i)=f(n-1)\bullet G(n)-\sum_{i<n-1}(f(i+1)-f(i))\bullet G(i+1)$, with indices natural and subtraction of indices truncated at zero.

Source: Mathlib, [`Finset.sum_range_by_parts`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Module.lean#L60 "Finset.sum_range_by_parts").
