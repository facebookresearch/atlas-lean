# Pascal's recursion for binomial coefficients

For natural $n,k$, the binomial coefficient is defined by $\binom n0=1$, $\binom0{k+1}=0$, and $\binom{n+1}{k+1}=\binom nk+\binom n{k+1}$. This recursion is defined for every pair of natural numbers and gives $\binom nk=0$ when $k>n$.

Source: Mathlib, [`Nat.choose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L51 "Nat.choose").
