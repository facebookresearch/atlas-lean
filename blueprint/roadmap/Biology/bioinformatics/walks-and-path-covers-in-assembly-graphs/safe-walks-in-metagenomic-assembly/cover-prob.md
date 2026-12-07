# Coverage probability

`coverProb n L N` is the normalized count
`Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount` of the start tuples
`T : Fin N → Fin (n - L + 1)` with `Covers L T`: their number divided by `(n - L + 1) ^ N`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 3 (the probability that the randomly located reads cover the entire original sequence).
