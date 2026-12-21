# The product of $d$ consecutive nonnegative integers is divisible by $d!$

For all nonnegative integers $a$ and $d$,

$$d!\mid\prod_{0\le j<d}(a+j).$$

For $d=0$ the empty product and $0!$ are both $1$. For $a=0$ and $d>0$ the product is zero.

## Sources

- Mathlib, [`Nat.factorial_dvd_ascFactorial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L277-L278), with the [rising product and its boundary cases](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L198-L215).
