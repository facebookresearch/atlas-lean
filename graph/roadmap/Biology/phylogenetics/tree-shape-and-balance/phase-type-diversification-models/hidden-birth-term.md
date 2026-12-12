# Hidden Birth Term

`hiddenBirthTerm b d x 0 z = noEvent b d z`. For `n + 1`, integrate over the first
birth at elapsed time `s ∈ [0, z]` with density `2 * b * noEvent b d s *
extinctionProb b d (x + z - s)`: either daughter may be retained while the other has no
descendants after `x + z - s`. The remaining `n` births run over `z - s`. Uses `b > 0`,
`d ≥ 0` and `x, z ≥ 0`.
