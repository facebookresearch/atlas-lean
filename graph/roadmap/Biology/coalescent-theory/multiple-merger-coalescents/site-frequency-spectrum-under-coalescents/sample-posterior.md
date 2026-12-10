# Sample Posterior

The **posterior** `Q(A | c)` of a set `A` of measures `Λ`, for the prior `Q` and the
likelihood `sampleLikelihood (μ Λ) c` of the type counts `c`, where `μ Λ` is the law of the
type frequencies under `Λ`: `Q(A | c) = ∫_A P^Λ(c) Q(dΛ) / ∫ P^Λ(c) Q(dΛ)` (Koskela, Jenkins
and Spanò 2018, Section 3). It is `0` when the denominator is `0` (`ENNReal` division).
