# Regrouping a formal series by a distinguished variable

Let $R$ be a commutative semiring with identity. Let $w=(w_i)_{i\in I}$ be indeterminates indexed by an arbitrary set $I$, possibly empty, and let $z$ be a distinct indeterminate. Regrouping a multivariate formal power series by the exponent of $z$ defines the $R$-algebra isomorphism

$$
\Phi:R[[z,w]]\longrightarrow (R[[w]])[[z]].
$$

Its coefficient of $z^n$ collects the terms of $z$-exponent $n$ as a formal series in $w$. The inverse puts this family of coefficient series back into a single series in all the variables.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.optionEquivLeft](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Equiv.lean#L118 "MvPowerSeries.optionEquivLeft").
