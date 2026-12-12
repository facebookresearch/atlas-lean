# Approximate reconstruction algorithms

For read lengths `L n`, numbers of reads `N n`,
an error rate `ε`, an approximation factor `C` and a failure probability `δ`, a family `A n` of
maps from multisets of words to words is an approximate reconstruction algorithm when, for all
large `n`, `1 - δ ≤ prob {ω | Succeeds ε C (A n) ω}` on `Outcome α n (L n) (N n)`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 2, the goal (2) and the definition of an approximate reconstruction algorithm for error rate `ε` with approximation factor `C`.
