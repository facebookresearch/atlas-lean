# A constant left factor in an interval integral

Let $K$ be a normed division ring that is a normed algebra over $\mathbb R$. For a measure $\mu$ on the Borel sets of $\mathbb R$, any $a,b\in\mathbb R$, any $c\in K$ and any function $f:\mathbb R\to K$, the oriented integrals satisfy

$$
\int_a^b c f(t)\,d\mu(t)=c\int_a^b f(t)\,d\mu(t).
$$

The Bochner integral is taken to be zero when the integrand is not interval integrable or when the target space is not complete.

## Sources

- Mathlib, [`intervalIntegral.integral_const_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L822-L824).
- Mathlib, [`MeasureTheory.integral_undef`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L203-L205) and [`MeasureTheory.integral_of_not_completeSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L214-L216), for the zero conventions.
