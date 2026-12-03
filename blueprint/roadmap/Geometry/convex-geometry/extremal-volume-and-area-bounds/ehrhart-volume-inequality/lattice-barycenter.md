# Barycenter

For a set `K ⊆ ℝⁿ` (as `Fin n → ℝ`), the barycenter is
`V(K)⁻¹ ∫ x in K, x ∂volume`, the inverse normalized volume scaling the vector
(Bochner) integral of the identity over `K` with respect to Lebesgue measure.
By `MeasureTheory.setAverage_eq` this unfolds to the set average
`⨍ x in K, x ∂volume`, so on compact `K` the coordinatewise reading holds by
`MathlibExt.Geometry.Convex.setAverage_id_apply`: coordinate `i` is
`V(K)⁻¹ ∫ x in K, x i ∂volume`. Integrability on compact bodies is by
`ContinuousOn.integrableOn_compact` applied to the identity.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, `ComparatorChallenges/F_EhrhartVolumeInequality.lean`, `barycenter` (lines 27–28): https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L10-L42
