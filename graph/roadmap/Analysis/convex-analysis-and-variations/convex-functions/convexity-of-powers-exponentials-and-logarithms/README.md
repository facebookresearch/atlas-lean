# Convexity of powers, exponentials and logarithms

The real exponential is strictly convex on the whole real line: for distinct real $x,y$ and $0<t<1$, $\exp((1-t)x+ty)<(1-t)\exp(x)+t\exp(y)$.

## Idea

The graph lies below every chord joining two different points on it. Taking logarithms converts this comparison between an arithmetic mean and an exponential into one about geometric means.

## Statements

- [Strict convexity of the exponential](strict-convexity-of-the-exponential.md) (`strictConvexOn_exp`)

## In Mathlib

- [`NNReal.strictConcaveOn_rpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/SpecificFunctions/Pow.lean#L37 "NNReal.strictConcaveOn_rpow") — Concavity of a nonnegative base raised to a real exponent between zero and one (`Mathlib/Analysis/Convex/SpecificFunctions/Pow`).
- [`strictConcaveOn_log_Ioi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean#L66 "strictConcaveOn_log_Ioi") — Strict concavity of the real logarithm on the positive ray (`Mathlib/Analysis/Convex/SpecificFunctions/Basic`).
