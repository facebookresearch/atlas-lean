# Additivity of the oriented interval integral

Let $a,b\in\mathbb R$, let $\mu$ be a Borel measure on $\mathbb R$, and let $E$ be a real normed vector space. Suppose $f,g:\mathbb R\to E$ are each integrable for $\mu$ on both $(a,b]$ and $(b,a]$. Then

$$
\int_a^b (f(x)+g(x))\,d\mu(x)=\int_a^b f(x)\,d\mu(x)+\int_a^b g(x)\,d\mu(x).
$$

Each [oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) is the integral over $(a,b]$ minus the integral over $(b,a]$. When $a=b$ all three vanish. Completeness of $E$ is not required: if $E$ is not complete, the Bochner integrals are zero by convention.

## Sources

- [Mathlib, `intervalIntegral.integral_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L780-L783).
