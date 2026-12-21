# Every element of an algebraically closed field has roots of every positive order

Let $k$ be an algebraically closed field: every polynomial over $k$ splits there. For every $x\in k$ and every positive natural number $n$ there exists $z\in k$ with $z^n=x$. The element $x$ may be zero.

## Idea

Instead of solving a power equation directly, look at the polynomial $T^n-x$. For $n>0$ it has positive degree, so a root in the field gives the desired element. See the [pinned proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Basic.lean#L81 "IsAlgClosed.exists_pow_nat_eq").

## Statements

- [Existence of roots of arbitrary positive order](existence-of-roots-of-arbitrary-positive-order.md) — `IsAlgClosed.exists_pow_nat_eq`.
