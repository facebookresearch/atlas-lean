# Norm bound on an interval in either orientation

Let $E$ be a real normed vector space, $f:\mathbb R\to E$ a function and $\mu$ a measure on the Borel sets of $\mathbb R$. For all real $a,b$,

$$
\left\|\int_a^b f(t)\,d\mu(t)\right\|
\le \int_{(\min(a,b),\max(a,b)]} \|f(t)\|\,d\mu(t).
$$

The left integral is oriented, the right one is a set integral. Both use the Bochner convention of zero for a nonintegrable integrand.

## Sources

- Mathlib, [`intervalIntegral.norm_integral_le_integral_norm_uIoc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L745-L748).
