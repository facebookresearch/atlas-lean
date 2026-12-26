# The zero of the integer-indexed Fibonacci sequence

Let $F_r$ denote the integer Fibonacci numbers, with $F_0=0$, $F_1=1$,
$F_{k+2}=F_{k+1}+F_k$ for integers $k\ge 0$, and $F_{-k}=(-1)^{k-1}F_k$
for integers $k\ge 1$. For every integer $r$,

$$
F_r=0\quad\Longleftrightarrow\quad r=0.
$$

## Sources

- Mathlib, [`Int.fib_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Fib/Basic.lean#L88 "Int.fib_eq_zero").
