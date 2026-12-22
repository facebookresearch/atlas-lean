# The reduced denominator of a product divides the product of the denominators

Let $r,s\in K(X)$ for a field $K$, and write $D_u\in K[X]$ for the normalized monic denominator of a rational function $u$. Then in $K[X]$ one has

$$D_{rs}\mid D_r D_s.$$

Neither input needs to be nonzero.

## Sources

- A. Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern, 2013/14, Lemma and Definition 6.2(b), p. 52, for the denominator in the usual product of fraction representatives. The pinned statement concerns divisibility after reducing the result, not equality of denominators.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RatFunc.denom_mul_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Basic.lean#L1050 "RatFunc.denom_mul_dvd").
