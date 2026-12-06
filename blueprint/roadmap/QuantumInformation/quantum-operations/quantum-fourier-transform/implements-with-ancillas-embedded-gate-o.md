# The Hadamard gate with one clean ancilla as spectator

For a qubit `p < n`, the exact
gate `embeddedGate omegaH p n` on `n + 1` qubits, with the clean ancilla `n` as spectator,
implements `singleQubitGate n p hadamard` up to the global phase `e^{iπ/4}`; for `n = 1` this
is the one-qubit Hadamard gate.
