# Monotonicity of a nonnegative integral under almost inclusion

Let $\mu$ be a measure on a measurable space $X$. Let $E$ be a partially ordered real normed vector space whose order is compatible with translation and multiplication by nonnegative scalars and whose order relation is closed in $E\times E$. Let $S,T\subseteq X$ satisfy $x\in S\Rightarrow x\in T$ for $\mu$-almost every $x$. If $f:X\to E$ is integrable on $T$ and nonnegative almost everywhere for the restriction of $\mu$ to $T$, then

$$
\int_S f\,d\mu\le\int_T f\,d\mu.
$$

The integrals are Bochner integrals for the restricted measures. No measurability of $S$ or $T$ is assumed.

## Sources

- Mathlib, [`MeasureTheory.setIntegral_mono_set`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L733-L736).
