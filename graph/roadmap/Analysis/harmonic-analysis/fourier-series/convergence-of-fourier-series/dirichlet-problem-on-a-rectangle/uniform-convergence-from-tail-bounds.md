# Uniform convergence from a summable bound on the tail

Let $S$ be a subset of a set $X$, let $F$ be a complete normed abelian group, and let $f_n:X\to F$ for $n=0,1,\ldots$. Suppose $(M_n)_{n\ge 0}$ is a summable family of real numbers and there is an integer $N_0\ge 0$ such that

$$
\|f_n(x)\|\le M_n\qquad(n\ge N_0,\ x\in S).
$$

Then, uniformly for $x\in S$,

$$
\sum_{n=0}^{N-1} f_n(x)\longrightarrow \sum_{n=0}^{\infty}f_n(x)\qquad(N\to\infty).
$$

Summability of the family and the infinite sum on the right use limits over finite subsets of the nonnegative integers ordered by inclusion. The set $S$ may be empty.

## Sources

- The mathlib Community, *mathlib4*, [`tendstoUniformlyOn_tsum_nat_eventually`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/FunctionSeries.lean#L80-L86).
