# Reconstruction succeeds on an outcome

`Succeeds ε C A ω` holds when, for every
admissible corruption `R` of the reads of `ω` (`IsCorruption ε ω R`), the output of `A` on the
received multiset satisfies `(editDistance (sequenceOf ω) (A (received R))).ret.distance ≤ C ε n`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 2, conditions (1) and (2).
