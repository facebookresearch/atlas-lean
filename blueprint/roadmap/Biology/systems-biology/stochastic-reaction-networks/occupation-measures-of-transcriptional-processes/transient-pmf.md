# Transient PMF

Transient law: the Poisson mass at count `x` with mean `meanTraj α β y₀ t`,
via Mathlib's `ProbabilityTheory.poissonMeasure`. For `t ≥ 0` under the source
parameters this is `exp(-y(t)) * y(t)^x / x! `; for negative means
`Real.toNNReal` totalizes to `0`.
