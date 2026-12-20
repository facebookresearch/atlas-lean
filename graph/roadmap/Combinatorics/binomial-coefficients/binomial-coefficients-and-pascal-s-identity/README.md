# Binomial coefficients and Pascal's identity

For natural $n,k$, the binomial coefficient is defined by $\binom n0=1$, $\binom0{k+1}=0$, and $\binom{n+1}{k+1}=\binom nk+\binom n{k+1}$. This recursion is defined for every pair of natural numbers and gives $\binom nk=0$ when $k>n$.

## Idea

Distinguish one element of an $(n+1)$-element set. A choice of $k+1$ elements either includes it, leaving $k$ others to choose, or avoids it entirely.

## Statements

- [Pascal's recursion for binomial coefficients](pascal-s-recursion-for-binomial-coefficients.md) (`Nat.choose`)

## In Mathlib

- [`Nat.cast_choose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Cast.lean#L35 "Nat.cast_choose") — For $k\le n$, the image of $\binom nk$ in a characteristic-zero division semiring equals $n!/(k!\,(n-k)!)$, with the factorials cast into that semiring.
