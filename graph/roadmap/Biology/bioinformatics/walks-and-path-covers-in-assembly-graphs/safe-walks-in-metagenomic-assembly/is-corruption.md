# Admissible corruptions of the reads

`IsCorruption ε ω R` holds when every received
word is within edit distance `ε L` of the true read:
`(editDistance (read ω i) (R i)).ret.distance ≤ ε L` for every `i : Fin N`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 2, condition (1).
