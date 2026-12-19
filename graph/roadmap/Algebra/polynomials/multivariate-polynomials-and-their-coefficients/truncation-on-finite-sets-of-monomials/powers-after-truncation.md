# A power computed with a final truncation

Let $R$ be a commutative semiring with identity and $f$ a formal power series over $R$ in any set of variables. Choose a finite set $S$ of finitely supported exponent vectors that is closed downwards for the coordinatewise order. Denote by $T_S$ the operation of keeping just those coefficients and returning a polynomial.

For every natural number $k$, including zero,

$$T_S\bigl((T_S(f))^k\bigr)=T_S(f^k).$$

In the left expression the polynomial $T_S(f)$ is included back into formal series before taking the power. Both expressions end in a truncation; the statement does not discard that outer operation.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.truncFinset_truncFinset_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Trunc.lean#L144 "MvPowerSeries.truncFinset_truncFinset_pow").
