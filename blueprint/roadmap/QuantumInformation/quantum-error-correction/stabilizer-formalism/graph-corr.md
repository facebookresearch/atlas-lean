# Correlation operator `K_a` of a graph state

For a finite simple graph `G` on the qubits
`Fin n` and a vertex `a`, the operator `K_a = X_a ∏_{b ∈ N_a} Z_b`, as an element of the
`n`-qubit Pauli group (`Cslib.CodingTheory.PauliGroup`): `X` on qubit `a` and `Z` on exactly
the neighbours of `a`. The `x`-part is the `a`-th row of the identity matrix and the `z`-part
the `a`-th row of the adjacency matrix, so the tableau with these rows is `(I ∣ Γ)` written by
rows.
