# When a factorial is coprime to a modulus

Let $n$ and $d$ be nonnegative integers with $n\ne 1$. Write $p$ for the least prime divisor of $n$, taking $p=2$ when $n=0$. Then

$$\gcd(n,d!)=1\quad\Longleftrightarrow\quad d<p.$$

This includes $d=0$, with $0! = 1$.

## Sources

- Mathlib, [`Nat.coprime_factorial_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Factorial.lean#L31-L38), with [`Nat.minFac` and `Nat.minFac_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Defs.lean#L216-L223).
