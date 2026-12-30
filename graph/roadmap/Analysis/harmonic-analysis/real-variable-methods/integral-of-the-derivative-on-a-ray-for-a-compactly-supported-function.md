# Integral of the derivative on a ray for a compactly supported function

Let $E$ be a complete real normed space and let $f:\mathbb R\to E$ be continuously differentiable. Suppose the closure of $\{t\in\mathbb R:f(t)\ne 0\}$ is compact. For every $b\in\mathbb R$ the Bochner integral with respect to Lebesgue measure satisfies

$$
\int_{(b,\infty)} f'(t)\,dt=-f(b).
$$

## Sources

- Mathlib, [`HasCompactSupport.integral_Ioi_deriv_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean#L834-L840 "HasCompactSupport.integral_Ioi_deriv_eq").
