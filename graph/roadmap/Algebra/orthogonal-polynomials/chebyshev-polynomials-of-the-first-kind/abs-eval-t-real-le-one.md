# Chebyshev polynomials are bounded by one on [−1, 1]

Let $n$ be an integer and let $T_n$ be the [Chebyshev polynomial of the first kind](chebyshev-t.md) with real coefficients. Then $|T_n(x)| \le 1$ for every real number $x$ with $|x| \le 1$.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), 2nd ed., SIAM, 2003, §6.11.1: the trigonometric form (6.109) of $C_k$ on $[-1, 1]$, p. 209, and the remark that the maximum of $C_k$ on $[-1, 1]$ is $1$, p. 210.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Chebyshev.abs_eval_T_real_le_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/RootsExtrema.lean#L45 "Polynomial.Chebyshev.abs_eval_T_real_le_one").
