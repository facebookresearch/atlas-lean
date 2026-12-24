# Which polynomials survive a truncation unchanged?

Let $R$ be a commutative semiring with identity, $I$ any set of variables and $S$ a finite set of monomial exponents. Regard a polynomial $p$ over $R$ as a formal series in the same variables, and write $T_S$ for the polynomial obtained by keeping only coefficients indexed by $S$.

$$T_S(p)=p\quad\Longleftrightarrow\quad \operatorname{supp}(p)\subseteq S.$$

Here the support consists of exponents with nonzero coefficient. Not every exponent in $S$ needs to occur in $p$, and $S$ need not be closed under taking divisors.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.truncFinset_coe_eq_self_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Trunc.lean#L166 "MvPowerSeries.truncFinset_coe_eq_self_iff").
