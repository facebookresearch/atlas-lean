# The number of `n`-qubit stabilizer states up to global phase

The type of `n`-qubit
stabilizer states is the subtype of vectors admitting some stabilizer group
(`Cslib.StabilizerGroupWanted.IsStabilizerState`); two states are identified when they differ by
a global phase, that is `φ = c • ψ` for some `c : ℂ` with `‖c‖ = 1`, the uniqueness relation of
`Cslib.StabilizerGroupWanted.stabilizer_group_state`. The count is the `Nat.card` of the `Quot`
by this relation (hence `0` if there were infinitely many classes).
