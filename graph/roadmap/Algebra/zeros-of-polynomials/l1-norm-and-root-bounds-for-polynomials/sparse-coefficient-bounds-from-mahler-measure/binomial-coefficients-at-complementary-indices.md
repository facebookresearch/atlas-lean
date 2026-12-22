# Binomial coefficients at complementary indices

For integers $n,k$ with $0\le k\le n$, write $\binom nk$ for the number of $k$-element subsets of an $n$-element set. Then

$$
\binom{n}{n-k}=\binom{n}{k}.
$$

The indices $0$ and $n$ are included, also when $n=0$.

## Sources

- Mathlib: [Nat.choose_symm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L196 "Nat.choose_symm").
