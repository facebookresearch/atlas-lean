# Operator norm bound for a bilinear map

Let $E,F,G$ be seminormed spaces over nontrivially normed fields and let $B$ be a continuous semilinear map from $E$ to the continuous semilinear maps $F→G$, using compatible isometric homomorphisms into the output scalar field. For all $x∈E$ and $y∈F$, $‖B(x)(y)‖≤‖B‖‖x‖‖y‖$. The norm of $B$ is the operator norm of the curried map.

## Idea

First bound the evaluation at $x$ as an operator on $F$. Evaluating that operator on $y$ introduces the second input norm.

## Statements

- [Evaluating in two slots costs the product of the input norms](evaluating-in-two-slots-costs-the-product-of-the.md) (`ContinuousLinearMap.le_opNorm₂`)

## In Mathlib

- [`ContinuousLinearMap.opNorm_mul_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Mul.lean#L50 "ContinuousLinearMap.opNorm_mul_le") — A norm bound for multiplication as a bilinear operator.
