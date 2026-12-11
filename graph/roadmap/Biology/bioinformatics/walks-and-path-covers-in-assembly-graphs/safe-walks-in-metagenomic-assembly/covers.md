# Coverage of a sequence by reads

For starts `T : Fin N → Fin (n - L + 1)` of reads of
length `L`, `Covers L T` holds when every position `p : Fin n` lies in some read:
`T i ≤ p < T i + L` for some `i`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 3 (the randomly located reads cover the entire original sequence).
