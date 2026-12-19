# Translation of a Lebesgue interval integral

Let $E$ be a real normed vector space and let $f:\mathbb R\to E$. For all real $a,b,d$, the oriented Lebesgue interval integrals satisfy

$$
\int_a^b f(t+d)\,dt=\int_{a+d}^{b+d}f(s)\,ds.
$$

The Bochner integral is taken to be zero when the integrand is not interval integrable or when the target space is not complete.

## Sources

- Mathlib, [`intervalIntegral.integral_comp_add_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L959-L965).
- Mathlib, [`MeasureTheory.integral_undef`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L203-L205) and [`MeasureTheory.integral_of_not_completeSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L214-L216), for the zero conventions.
