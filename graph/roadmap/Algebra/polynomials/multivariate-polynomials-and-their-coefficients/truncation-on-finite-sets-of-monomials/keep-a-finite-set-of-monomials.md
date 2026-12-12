# Keeping finitely many monomials of a formal series

Let $R$ be a commutative semiring with identity and $I$ any set of variables. A monomial $X^\alpha$ has an exponent vector $\alpha:I\to\mathbb N$ with finite support. Let $S$ be a finite set of such vectors, with no closure condition.

The truncation $T_S$ is the $R$-linear map from formal power series in these variables to polynomials given by

$$T_S(f)=\sum_{\alpha\in S} f_\alpha X^\alpha,$$

where $f_\alpha$ is the coefficient of $X^\alpha$ in $f$. The chosen set $S$ is finite even when $I$ or the support of $f$ is infinite.

## Sources

- Benjamin Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Definition 8.1(i)–(ii), p. 42, for the coefficient description of series and the finite support of polynomials over a field in finitely many variables.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.truncFinset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Trunc.lean#L70 "MvPowerSeries.truncFinset").
