# Reduction formula for integrals of cosine powers

Let $a,b\in\mathbb R$ and let $n$ be a nonnegative integer. For the oriented interval integral,

$$
\int_a^b (\cos x)^{n+2}\,dx
=\frac{(\cos b)^{n+1}\sin b-(\cos a)^{n+1}\sin a}{n+2}
+\frac{n+1}{n+2}\int_a^b (\cos x)^n\,dx.
$$

The endpoints need not be ordered. For $n=0$ the integrand on the right is the constant one.

## Sources

- Mathlib, [`integral_cos_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L562-L568), with the variables at [line 44](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L44).
