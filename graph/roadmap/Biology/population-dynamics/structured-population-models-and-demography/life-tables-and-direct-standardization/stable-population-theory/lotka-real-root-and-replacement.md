# The real Lotka root and the replacement threshold

Let $\varphi\ge 0$ be measurable on $[0,\infty)$, not almost everywhere zero, with all exponential moments finite. Write $R_0=\int_0^\infty\varphi(a)\,da$ for the net reproduction ratio. There is exactly one real $r$ satisfying

$$
\int_0^\infty e^{-ra}\varphi(a)\,da=1.
$$

The sign of this growth rate is determined by replacement:

$$
r>0\iff R_0>1,\qquad r=0\iff R_0=1,\qquad r<0\iff R_0<1.
$$

## Depends on

- [Exponential integrability of net maternity](net-maternity-exponential-moments.md)
- [Lotka transform](../../matrix-population-models/char-fun.md)

## Proof depends on

- [Shape of the Lotka transform without an age cutoff](lotka-transform-on-the-real-line.md)
- [Lotka transform at zero](../../matrix-population-models/char-fun-zero.md)
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

Separate existence and uniqueness from the three sign equivalences for a given real root.

## Sources

- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicRoot.lean`, `charFun` and `sign_of_charFun_eq_one`, for the transform and the convention for $R_0$. The result without a last reproductive age is derived here.
