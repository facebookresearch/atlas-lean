# Reduced state on the low-order qubits

For a vector `ψ` on `n + a` qubits, this is the
`2 ^ n × 2 ^ n` matrix obtained from `|ψ⟩⟨ψ|` by tracing out the `a` high-order qubits: its entry
at `(s, t)` is $\sum_{r < 2^a} \psi(s + 2^n r) \, \overline{\psi(t + 2^n r)}$.
