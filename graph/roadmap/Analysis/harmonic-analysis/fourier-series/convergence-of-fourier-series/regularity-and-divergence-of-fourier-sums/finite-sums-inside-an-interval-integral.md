# Finite sums inside an interval integral

Let $E$ be a real normed vector space, $a,b\in\mathbb R$, $\mu$ a measure on the Borel sets of $\mathbb R$ and $F$ a finite subset of an index set. Suppose $f_i:\mathbb R\to E$ is interval integrable from $a$ to $b$ with respect to $\mu$ for every $i\in F$. Then

$$
\int_a^b \sum_{i\in F}f_i(t)\,d\mu(t)=\sum_{i\in F}\int_a^b f_i(t)\,d\mu(t).
$$

The integrals are oriented. If $E$ is not complete the Bochner integrals are zero.

## Sources

- Mathlib, [`intervalIntegral.integral_finsetSum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L785-L789).
- Mathlib, [`MeasureTheory.integral_of_not_completeSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L214-L216), for the incomplete target convention.
