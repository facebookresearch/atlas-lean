# The integral over one period is independent of the starting point

Let $E$ be a real normed vector space, $T\in\mathbb R$ and $f:\mathbb R\to E$ a function with $f(x+T)=f(x)$ for every real $x$. For all $s,t\in\mathbb R$ the oriented Lebesgue interval integrals satisfy

$$
\int_t^{t+T} f(x)\,dx=\int_s^{s+T} f(x)\,dx.
$$

No positivity condition on $T$ or integrability assumption is required. The Bochner integral is taken to be zero when the integrand is not interval integrable or when the target space is not complete.

## Sources

- Mathlib, [`MeasureTheory.integral_undef`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L203-L205) and [`MeasureTheory.integral_of_not_completeSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L214-L216), for the zero conventions.
- Mathlib, [`Function.Periodic.intervalIntegral_add_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic.lean#L344-L358).
