# An action monotone in both arguments

Let $G$ and $P$ each have a relation $\le$, and let a scalar operation send $(a,x)$ in $G\times P$ to $a\cdot x$ in $P$. Order compatibility means $a\cdot x\le a\cdot y$ whenever $x\le y$, and $a\cdot x\le b\cdot x$ whenever $a\le b$. No action or preorder laws are assumed.

## Idea

The usual multiplication on nonnegative reals satisfies both tests. Allowing a negative fixed factor would reverse rather than preserve the comparison.

## Statements

- [An action monotone in both arguments](statement.md) — `IsOrderedSMul`.

## In Mathlib

- [Monotonicity of scalar action when the scalar is fixed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Action.lean#L27 "smul_mono_right")
