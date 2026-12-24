# Bochner integral of a difference

Let $\mu$ be a measure on a measurable space $X$, and let $f,g:X\to E$ be integrable functions with values in a real normed vector space $E$. Then

$$
\int_X(f-g)\,d\mu=\int_X f\,d\mu-\int_X g\,d\mu.
$$

These Bochner integrals are defined to be zero if $E$ is not complete.

## Sources

- Mathlib, [`MeasureTheory.integral_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L260-L262).
