# Hasse differentiation of order $k$

Let $R$ be a unital semiring and let $k$ be a nonnegative integer. The **Hasse derivative of order $k$** is the $R$-linear operator $D_k:R[X]\to R[X]$ defined by

$$
D_k\!\left(\sum_{m\geq 0} a_m X^m\right)=\sum_{m\geq k}\binom{m}{k}a_m X^{m-k}.
$$

Only finitely many coefficients are nonzero. The binomial coefficient acts by repeated addition in $R$; the definition uses no division.

## Sources

- Felix Fontein, [*The Hasse derivative*](https://math.fontein.de/2009/08/12/the-hasse-derivative/), 12 August 2009, Definition and first assertion of the following theorem, for polynomials over a unital ring. The definition here also allows semirings without additive inverses. (not read; unverified)
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.hasseDeriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L59 "Polynomial.hasseDeriv"); the binomial formula is [Polynomial.hasseDeriv_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L62 "Polynomial.hasseDeriv_apply").
