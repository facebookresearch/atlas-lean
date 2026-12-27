# Cauchy–Goursat on an annulus with continuous boundary values

Let $E$ be a complex normed vector space, $c\in\mathbb C$, $0<a\le b$ real and $S\subseteq\mathbb C$ countable. Suppose $g:\mathbb C\to E$ is continuous on $\{z:a\le |z-c|\le b\}$ and complex differentiable at every $z\notin S$ with $a<|z-c|<b$. Then

$$
\oint_{|z-c|=b} g(z)\,dz=\oint_{|z-c|=a}g(z)\,dz.
$$

Both circles run counterclockwise once: at radius $s$ integrate $\gamma_s'(t)g(\gamma_s(t))$ on $[0,2\pi]$ with $\gamma_s(t)=c+s e^{it}$. The interior condition is empty for $a=b$. The integrals are Bochner integrals with value zero by convention if $E$ is incomplete.

## Sources

- Pinned Mathlib: [annular Cauchy–Goursat theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/CauchyIntegral.lean#L369-L381 "Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable").
- Pinned Mathlib: [parametrized circle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/CircleMap.lean#L31), [circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433-L434) and [Bochner integral conventions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L203-L216).
