# Hyperbolic sine of the inverse hyperbolic cosine

For every real $x\ge 1$,

$$
\sinh(\operatorname{arcosh} x)=\sqrt{x^2-1}.
$$

Here $\operatorname{arcosh} x=\log(x+\sqrt{x^2-1})$ and the square root is nonnegative.

## Sources

- Mathlib, [`Real.sinh_arcosh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Arcosh.lean#L85-L87), with [`Real.arcosh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Arcosh.lean#L61-L62) for the convention.
