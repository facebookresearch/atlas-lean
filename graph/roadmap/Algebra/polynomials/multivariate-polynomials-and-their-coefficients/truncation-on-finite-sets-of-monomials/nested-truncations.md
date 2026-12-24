# Truncating to a smaller set after a larger one

Let $R$ be a commutative semiring with identity and $I$ any set of variables. For a finite set $U$ of monomial exponents, $T_U(f)$ denotes the polynomial formed from the coefficients of a formal series $f$ at the exponents in $U$.

If $S\subseteq S'$ are two such finite sets, then for every series $f$,

$$T_S\bigl(T_{S'}(f)\bigr)=T_S(f).$$

On the left the polynomial $T_{S'}(f)$ is viewed as a formal series before the second truncation. Containment is enough; neither set is required to be closed under divisors.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.truncFinset_truncFinset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Trunc.lean#L115 "MvPowerSeries.truncFinset_truncFinset").
