# A sum of distinct powers is less than any higher power

Let $m\ge2$ and $n\ge0$ be integers, and let $S$ be a finite set of nonnegative integers, each less than $n$. Then

$$
\sum_{k\in S} m^k<m^n.
$$

If $S$ is empty, as it must be when $n=0$, the sum is $0$. For $n\ge1$ and $S=\{0,1,\ldots,n-1\}$, it is the geometric sum $1+m+\cdots+m^{n-1}$.

## Sources

- The mathlib Community, *mathlib4*, [`Nat.geomSum_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/GeomSum.lean#L194-L196).
