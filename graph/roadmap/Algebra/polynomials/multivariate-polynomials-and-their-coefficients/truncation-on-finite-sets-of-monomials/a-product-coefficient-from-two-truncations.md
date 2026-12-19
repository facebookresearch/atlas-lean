# A product coefficient from two finite lower sets

Let $R$ be a commutative semiring with identity and let $f,g$ be formal series over $R$ in any set $I$ of variables. Order the finitely supported exponent vectors coordinatewise. A set of exponents is **lower** if it contains every $\beta\leq\gamma$ as soon as it contains $\gamma$; in monomial notation this means it contains all divisors of each of its monomials.

Let $S$ and $S'$ be two finite lower sets and choose $\alpha\in S\cap S'$. If $T_U$ keeps the coefficients at the exponents in $U$ and returns a polynomial, then

$$[X^\alpha]\bigl(T_S(f)\,T_{S'}(g)\bigr)=[X^\alpha](fg).$$

The sets can differ. On the left one multiplies two polynomials; on the right one takes the indicated coefficient of the formal series product. The equality is at the specified exponent, not an equality of those two products.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul₂](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Trunc.lean#L127 "MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul₂").
