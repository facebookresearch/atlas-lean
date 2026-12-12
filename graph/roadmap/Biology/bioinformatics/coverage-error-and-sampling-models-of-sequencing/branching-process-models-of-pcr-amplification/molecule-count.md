# Molecule counts of the PCR branching process

`moleculeCount v K U z₀` is the
size-dependent splitting process started from `z₀` molecules with splitting probability
`replicationProb v K`: `moleculeCount v K U z₀ (n + 1) = Z + #{j < Z | U n j ≤ v K / (K + Z)}`
with `Z = moleculeCount v K U z₀ n`.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (1), and Proofs, proof of Theorem 2 (coupling construction), https://doi.org/10.1007/s00285-017-1154-1.
