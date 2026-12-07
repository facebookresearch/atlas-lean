# Conjugation rule for CNOT

For a control `c` and a target `t` with `c ≠ t` (`hct`) and
every `P : PauliGroup n`, `toMatrix (conjCnot c t P) = C (toMatrix P) C*` with
`C = Clifford.cnotAt c t`.
