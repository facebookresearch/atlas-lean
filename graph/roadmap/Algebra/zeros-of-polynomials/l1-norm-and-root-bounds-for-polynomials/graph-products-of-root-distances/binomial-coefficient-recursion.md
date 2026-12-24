# Binomial coefficients by recursion

For nonnegative integers $n,k$, the binomial coefficients are specified recursively by

$$
\binom n0=1,\qquad \binom0{k+1}=0,\qquad
\binom{n+1}{k+1}=\binom nk+\binom n{k+1}.
$$

## Sources

- Mathlib: [Nat.choose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L51 "Nat.choose").
