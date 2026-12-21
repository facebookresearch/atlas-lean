# Termwise differentiation of series

Let $K$ be a real- or complex-like normed field and $F$ a Banach space over $K$. Suppose each $g_i:K→F$ has derivative $v_i(y)$ at every $y$, and $‖v_i(y)‖≤u_i$ for all $i,y$, where $(u_i)$ is a summable real family. If the family of values is summable at one point, then at every $y$ the function $z↦∑_i g_i(z)$ has derivative $∑_i v_i(y)$.

## Idea

A bound independent of the evaluation point controls the tails of the derivative sum. Convergence at one point fixes the constants of integration.

## Statements

- [A summable bound on the derivatives](a-summable-bound-on-the-derivatives.md) (`hasDerivAt_tsum`)

## In Mathlib

- [Uniform summation from a summable majorant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/TsumUniformlyOn.lean#L35 "HasSumUniformlyOn.of_norm_le_summable") (`Mathlib/Topology/Algebra/InfiniteSum/TsumUniformlyOn`)
