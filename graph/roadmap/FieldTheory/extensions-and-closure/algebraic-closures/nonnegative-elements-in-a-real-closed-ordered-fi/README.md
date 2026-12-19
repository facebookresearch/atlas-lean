# Nonnegative elements in a real closed ordered field have roots of every positive integer order

Let $R$ be a real closed field with a linear order compatible with addition and multiplication. For $x\in R$ with $0\le x$ and any nonzero natural number $n$, there exists $y\in R$ with $x=y^n$. The conclusion does not prescribe the sign of $y$, and $x=0$ is allowed.

## Idea

The order enters in one place: [nonnegative elements are exactly the squares](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Basic.lean#L114 "IsRealClosed.nonneg_iff_isSquare"). Once the element is known to be a square, the [root theorem for squares](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Basic.lean#L91 "IsRealClosed.exists_eq_pow_of_isSquare") supplies a root for every positive exponent.

## Statements

- [Root extraction for a nonnegative element in a real closed ordered field](root-extraction-for-a-nonnegative-element-in-a-r.md) — `IsRealClosed.exists_eq_pow_of_nonneg`.
