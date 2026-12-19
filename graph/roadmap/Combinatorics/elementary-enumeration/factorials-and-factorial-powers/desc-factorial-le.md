# Monotonicity of falling factorials

For nonnegative integers $n$ and $j$, let $n^{\underline j}$ be the product of
$j$ factors starting at $n$ and descending by one, with subtraction truncated
at zero. The empty product is $1$, and the product is $0$ if $j>n$.
For any nonnegative integers $k \le m$ and any $j \ge 0$,

$$
k^{\underline j} \le m^{\underline j}.
$$

## Sources

- Mathlib, [the falling factorial `Nat.descFactorial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L332-L334), [its zero case `Nat.descFactorial_eq_zero_iff_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L366-L372) and [the comparison `Nat.descFactorial_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L429-L436).
