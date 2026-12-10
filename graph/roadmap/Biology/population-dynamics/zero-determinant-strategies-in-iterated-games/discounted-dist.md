# Normalized discounted sum of the round distributions of the iterated prisoner's dilemma

For strategies `σ` of player I and `τ` of player II and a real `δ`,
`discountedDist σ τ δ o = (1 - δ) ∑' t, δ ^ t · outcomeDist σ τ t o`, written with the discounted
value `discountedValue`; `∑'` is Mathlib's sum, which is `0` for a family that is not summable.
For `0 ≤ δ < 1` this is what Hilbe, Traulsen and Sigmund call the (Abelian) mean distribution.

## Sources

- C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52, Eq. (5).
