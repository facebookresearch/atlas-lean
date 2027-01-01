# Taylor remainder of the real exponential at zero

For every integer $n\ge 0$, the Taylor expansion of the real exponential at zero satisfies

$$e^x-\sum_{k=0}^n\frac{x^k}{k!}=o(x^n)\qquad(x\to 0,\ x\in\mathbb R).$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Analysis/SpecialFunctions/Exp.lean`, `Real.exp_sub_sum_range_succ_isLittleO_pow`.
