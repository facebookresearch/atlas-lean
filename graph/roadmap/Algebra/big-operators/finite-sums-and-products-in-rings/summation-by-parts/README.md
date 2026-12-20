# Summation by parts

Let $f$ be a sequence in a ring and $g$ a sequence in a left module over it, with scalar multiplication denoted by $\bullet$. Write $G(k)=\sum_{i<k}g(i)$. For each natural number $n$, $\sum_{i<n}f(i)\bullet g(i)=f(n-1)\bullet G(n)-\sum_{i<n-1}(f(i+1)-f(i))\bullet G(i+1)$, with indices natural and subtraction of indices truncated at zero.

## Idea

Writing a term of the second sequence as a difference of successive partial sums makes neighboring summands cancel. The last partial sum produces the boundary term.

## Statements

- [Summation by parts](statement.md) — `Finset.sum_range_by_parts`.
