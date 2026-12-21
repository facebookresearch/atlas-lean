# One-sided lower bound for round-down

For `1 ≤ p` and any rational `x`, every representable `y ≤ x` (`IsFloatIn p qmin qmax y`) satisfies `y ≤ rd p qmin x`. In particular, when `qmin ≤ qmax` and `|x| ≤ maxFloat p qmax`, `rd x` is the greatest format member at most `x`.
