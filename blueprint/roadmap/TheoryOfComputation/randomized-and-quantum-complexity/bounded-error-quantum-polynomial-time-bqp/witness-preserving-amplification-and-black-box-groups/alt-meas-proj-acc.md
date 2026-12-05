# Accepting projector of a fixed verifier

For an input `x`, `m` witness qubits, `a`
ancilla qubits and a gate list `gs` with circuit matrix `V = circuitMatrix (|x| + m + a) gs`,
this is the matrix `V† (|1⟩⟨1|_out ⊗ I) V`, the output-qubit projector `acceptProjector`
conjugated by `V`. It is an orthogonal projector when `V` is unitary, as it is for a verifier
whose gates are all well-formed.
