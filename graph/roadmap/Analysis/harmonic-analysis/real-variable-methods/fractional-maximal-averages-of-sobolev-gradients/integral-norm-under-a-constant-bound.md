# Norm of an integral under a constant bound

Let $\mu$ be a finite measure on a measurable space $X$, let $E$ be a real normed vector space and let $f:X\to E$. If $\|f(x)\|\le C$ for $\mu$-almost every $x$, where $C\in\mathbb R$, then

$$
\left\|\int_X f\,d\mu\right\|\le C\,\mu(X).
$$

The mass is read as a real number. The Bochner integral is zero for a nonintegrable function or if the target is not complete.

## Sources

- Mathlib, [`MeasureTheory.norm_integral_le_of_norm_le_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1013-L1018).
