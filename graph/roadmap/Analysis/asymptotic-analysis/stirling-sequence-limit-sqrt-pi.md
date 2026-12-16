# The Stirling sequence tends to the square root of pi

For a natural number $n$ put

$$s_n=\frac{n!}{\sqrt{2n}\,(n/e)^{n}},$$

with $s_0=0$, the quotient by $0$ being read as $0$. Then $s_n\to\sqrt\pi$ as $n\to\infty$.

## Sources

- Mathlib, [`Stirling.tendsto_stirlingSeq_sqrt_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Stirling.lean#L209 "Stirling.tendsto_stirlingSeq_sqrt_pi").
