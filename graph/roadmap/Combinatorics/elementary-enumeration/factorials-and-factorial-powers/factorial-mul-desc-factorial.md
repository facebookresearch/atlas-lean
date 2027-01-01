# Splitting a factorial at a falling factorial

Let $n$ and $j$ be integers with $0 \le j \le n$. Write $n^{\underline j}$ for
the product of the $j$ consecutive integers starting at $n$ and counting down,
with $n^{\underline 0}=1$. Then

$$
(n-j)!\,n^{\underline j}=n!.
$$

## Sources

- Mathlib, [the falling factorial `Nat.descFactorial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L332-L334) and [the identity `Nat.factorial_mul_descFactorial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L402-L409).
