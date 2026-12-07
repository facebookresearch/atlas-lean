# Finite conditional Lebesgue expectation of `|w|`

If `w` satisfies the contract, then
`μ⁻[ofReal |w| | m] < ∞` almost surely, for every `m` and `μ`. Hence both sides of
`IsCenteredNoise.condLExp_pos_eq_neg` are finite almost surely. When `w` is a.e.-measurable,
`m ≤ m0` and `μ.trim` is σ-finite, `μ⁻[ofReal |w| | m]` is the conditional first absolute moment
of `w`, and that equality is therefore a genuine centering condition. Outside that setting it
need not be: if `m ≤ m0` fails or `μ.trim` is not σ-finite, `μ⁻[· | m]` is `0` and every `w`
satisfies the contract, and a nonnegative `w` that is not a.e.-measurable can satisfy it with
envelope `0` without being almost everywhere `0`.
