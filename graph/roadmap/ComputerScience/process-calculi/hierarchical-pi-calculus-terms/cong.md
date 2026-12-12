# Structural congruence

**Structural congruence** (D'Osualdo and Ong, Definition 1). It is the least congruence
under which `∥` is associative and commutative with neutral element `0`, `+` is associative and
commutative with neutral element `0` (the empty choice, congruent to the process `0`),
`ν(x : t).0 ≡ 0`, adjacent restrictions commute (`ν a.ν b.P ≡ ν b.ν a.P`), replication unfolds
(`!M ≡ M ∥ !M`), and scope extrudes (`P ∥ ν a.Q ≡ ν a.(P ∥ Q)` when `a ∉ fn(P)`, which in de
Bruijn form lifts `P`). Labels move with their restrictions, and α-conversion is syntactic.
