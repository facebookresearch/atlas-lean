# Single-qubit gate on `n` qubits:

The `2 × 2` matrix `U` acting on qubit `p`. The entry at
`(s, t)` is `U (qBit p s) (qBit p t)` when the basis indices `s` and `t` agree at every qubit
other than `p`, and `0` otherwise, as for `gateMatrix`. When `p ≥ n` it is `U 0 0` times the
identity.
