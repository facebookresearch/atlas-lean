# Logarithmic Potential

The logarithmic potential `Uμ(z) = -∫ log |z - w| dμ(w)`, as an extended integral.
For `ℓ(w) = log |z - w|`, this is `∫ ℓ⁻ - ∫ ℓ⁺`, with `log 0 = -∞`.
This is defined for every measure `μ`: when both `∫ ℓ⁻` and `∫ ℓ⁺` are infinite,
the value is `-∞` (`⊥`) by the `EReal` subtraction convention `⊤ - ⊤ = ⊥`
(`EReal.sub_top`). Under the probability and logarithmic-moment hypotheses of
`logarithmicPotential_locallyIntegrable`, `∫ ℓ⁺` is finite, so this ambiguous case
does not occur and the difference takes values in `(-∞, +∞]`.
