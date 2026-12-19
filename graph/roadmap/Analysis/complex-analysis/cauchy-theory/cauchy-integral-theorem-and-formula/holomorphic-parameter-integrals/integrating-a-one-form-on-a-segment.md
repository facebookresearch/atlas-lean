# Integrating a one-form on a segment

Let $K$ be a real or complex scalar field (`RCLike`), and let $E,F$ be normed spaces over $K$ with their real normed space structures. Let $\omega$ assign to each point of $E$ a continuous $K$-linear map from $E$ to $F$. For any $a,b\in E$, write $[a,b]$ for the path $t\mapsto a+t(b-a)$ on $[0,1]$, oriented from $a$ to $b$. Its curve integral satisfies

$$
\int_{[a,b]}\omega=\int_0^1\omega\bigl(a+t(b-a)\bigr)(b-a)\,dt.
$$

No regularity of $\omega$ is assumed. The curve integral integrates the form applied to the velocity. Both integrals use the Bochner convention of returning zero for an incomplete target or a nonintegrable integrand.

## Sources

- [Mathlib, `curveIntegral_segment`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean#L306-L311); [curve integral and completeness convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean#L119-L139).
