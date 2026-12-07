# The controlled `R_k` is Atlas-implementable exactly when `k ≤ 2`

For distinct qubits
`c, t < n`, `controlledR n c t k` is Atlas-implementable if and only if `k ≤ 2`. The reverse
direction uses the empty gate list at `k = 0` and, through `gateMatrix_controlledGate_zGate`
and `gateMatrix_controlledGate_sGate`, single controlled-`Z` and controlled-`S` gates at
`k = 1` and `k = 2`; the forward direction is `not_atlasImplementable_controlledR`.

## Sources

- R. de Wolf, arXiv:1907.09415v6, Section 4.5 (`R_1 = Z`, `R_2 = diag(1, i)`).
