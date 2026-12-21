# The real logarithm tends to negative infinity from the right at zero

As $x$ tends to zero through positive real numbers, $\log x$ tends to $-\infty$. Equivalently, for every $b\in\mathbb R$ there is $\delta>0$ such that $0<x<\delta$ implies $\log x<b$.

## Sources

- [Mathlib, `Real.tendsto_log_nhdsGT_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L353-L354).
