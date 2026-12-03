# Lattice-normalized volume

For a set `K ⊆ ℝⁿ` (as `Fin n → ℝ`), the
normalized volume `V(K)` is the real Lebesgue volume `volume.real K`, with no
factor of `n!`. The ambient `volume` is product Lebesgue measure, under which
the closed unit cube has volume one (`Real.volume_Icc_pi_toReal`). Strict
positivity on compact bodies with nonempty interior is
`MathlibExt.Geometry.Convex.volume_real_pos_of_isCompact_of_nonempty_interior`.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, `ComparatorChallenges/F_EhrhartVolumeInequality.lean`, `normalizedVolume` (lines 24–25): https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L10-L42
