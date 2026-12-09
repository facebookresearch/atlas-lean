# Formal logarithm of a series

Let $A$ be a commutative $\mathbb Q$-algebra. Let $L_A(t)$ be the formal series in $A[[t]]$ with constant coefficient zero and coefficient $(-1)^{n+1}/n$ in degree $n\ge 1$, mapped from $\mathbb Q$ to $A$.

For any $f\in A[[t]]$, $\operatorname{logOf}(f)$ is the result of applying Mathlib's total `PowerSeries.subst` operation to outer series $L_A$ and inner series $f-1$. This definition does not require a constant-coefficient hypothesis. When $f$ has constant coefficient one, the inner series has constant coefficient zero, so the result is the usual coefficientwise formal logarithm of $f$ (see [the univariate substitution coefficient formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Substitution.lean#L246 "PowerSeries.coeff_subst'")).

## Sources

- Mathlib, [`PowerSeries.logOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L95 "PowerSeries.logOf"); [coefficients of the series being substituted](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Log.lean#L55 "PowerSeries.coeff_log").
