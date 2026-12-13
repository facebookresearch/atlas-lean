# Transient PMF

Transient law: the Poisson mass at count `x` with mean `meanTraj α β y₀ t`,
via Mathlib's `ProbabilityTheory.poissonMeasure`. The source uses it for `t ≥ 0` under its
parameters; `Real.toNNReal` clamps a negative mean to `0` (point mass at `0`).
