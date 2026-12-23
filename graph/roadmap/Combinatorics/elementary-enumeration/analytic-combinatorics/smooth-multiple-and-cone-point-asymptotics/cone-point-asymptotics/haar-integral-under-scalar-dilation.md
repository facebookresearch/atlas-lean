# Haar integral under scalar dilation

Let $E$ be a finite-dimensional real normed space with its Borel $\sigma$-algebra, $d=\dim_{\mathbb R}E$, and $\mu$ an additive Haar measure on $E$. For any real normed space $F$, any function $f:E\to F$ and any real scalar $t$,

$$
\int_E f(tx)\,d\mu(x)=\left|(t^d)^{-1}\right|\int_E f(x)\,d\mu(x).
$$

Here the Bochner integral is zero for a nonintegrable integrand or an incomplete target. The conventions $0^0=1$ and $0^{-1}=0$ apply, including at $t=0$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`MeasureTheory.Measure.integral_comp_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/NormedSpace.lean#L84-L110 "MeasureTheory.Measure.integral_comp_smul").
- Same revision, [Bochner integral conventions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L203-L216).
