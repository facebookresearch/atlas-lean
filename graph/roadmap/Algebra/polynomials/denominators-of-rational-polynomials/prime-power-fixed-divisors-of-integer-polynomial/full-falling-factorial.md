# The falling factorial of full length

For a nonnegative integer $k$, the falling factorial of $k$ of length $k$ satisfies

$$
k^{\underline{k}}=\prod_{h=0}^{k-1}(k-h)=k!.
$$

The empty product for $k=0$ is $1$.

## Sources

- Mathlib: [`Nat.descFactorial_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L362 "Nat.descFactorial_self").
