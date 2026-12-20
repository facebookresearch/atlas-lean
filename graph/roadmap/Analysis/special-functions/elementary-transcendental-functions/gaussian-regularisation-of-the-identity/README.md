# Gaussian regularisation of the identity

For real parameters $\varepsilon,x$, the regularised identity takes the value $x\exp(-\varepsilon x^2)$. Here $\exp$ is the real exponential. The formula defines the function for every real $\varepsilon$; damping is an interpretation for $\varepsilon>0$, not a bound or convergence assertion in this definition.

## Idea

With positive parameter the Gaussian damps the tails while scarcely changing inputs close to zero. As the parameter decreases to zero, the range of inputs left nearly unchanged expands.

## Statements

- [Multiplication by a Gaussian cutoff](multiplication-by-a-gaussian-cutoff.md) (`Real.mulExpNegMulSq`)

## In Mathlib

- [Convergence of the regularised integrals for bounded continuous functions under a finite measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/MulExpNegMulSqIntegral.lean#L63 "tendsto_integral_mulExpNegMulSq_comp") (`Mathlib/Analysis/SpecialFunctions/MulExpNegMulSqIntegral`, `tendsto_integral_mulExpNegMulSq_comp`)
