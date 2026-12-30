# Multiplicity at zero and the least exponent

Let $R$ be a ring with identity, not necessarily commutative, and let $f\in R[X]$. Write $m_0(f)$ for the [root multiplicity](root-multiplicity.md) at zero. For $f\ne 0$ this is the least exponent with nonzero coefficient:

$$
m_0(f)=\min\{i\ge 0:[X^i]f\ne 0\},
$$

where $[X^i]f$ is the coefficient of $X^i$ for a nonnegative integer $i$. For $f=0$ both the multiplicity and the natural-number version of the least exponent are defined to be zero.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.rootMultiplicity_eq_natTrailingDegree'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L585-L594), with [`Polynomial.trailingDegree` and `Polynomial.natTrailingDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/TrailingDegree.lean#L43-L57) and the [zero convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/TrailingDegree.lean#L85-L87).
