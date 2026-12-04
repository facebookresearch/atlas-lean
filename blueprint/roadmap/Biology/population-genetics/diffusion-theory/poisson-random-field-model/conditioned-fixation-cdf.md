# Conditioned Fixation CDF

The distribution function `t ↦ ℙ*_x(τ₁ ≤ t)` of the fixation time under the law
conditioned on fixation: the conditional probability under `μ` (`ProbabilityTheory.cond`),
given the event `τ₁ ≠ ⊤`, of the event `τ₁ ≤ t`, where `τ₁ = hittingAfter X {1} 0` is the first
time at which `X` is `1` (`⊤` if there is none). When the event `τ₁ ≠ ⊤` is null, conditioning
on it gives the zero measure, and the value is `0`
(`conditionedFixationCDF_of_measure_eq_zero`).
