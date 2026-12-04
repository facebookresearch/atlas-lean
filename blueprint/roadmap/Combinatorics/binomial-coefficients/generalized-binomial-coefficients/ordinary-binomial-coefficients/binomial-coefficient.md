# The binomial coefficient

For natural numbers n,k, define binom(n,k) recursively by binom(0,0)=1, binom(0,k+1)=0, binom(n+1,0)=1 and binom(n+1,k+1)=binom(n,k)+binom(n,k+1).

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. — [source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean), Nat.choose, lines 44–56 and its recursion.
