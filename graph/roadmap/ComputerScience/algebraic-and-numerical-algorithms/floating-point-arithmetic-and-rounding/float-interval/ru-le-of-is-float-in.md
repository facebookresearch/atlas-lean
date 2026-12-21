# One-sided upper bound for round-up

For `1 ≤ p` and any rational `x`, every representable `y ≥ x` (`IsFloatIn p qmin qmax y`) satisfies `ru p qmin x ≤ y`. In particular, when `qmin ≤ qmax` and `|x| ≤ maxFloat p qmax`, `ru x` is the least format member at least `x`.
