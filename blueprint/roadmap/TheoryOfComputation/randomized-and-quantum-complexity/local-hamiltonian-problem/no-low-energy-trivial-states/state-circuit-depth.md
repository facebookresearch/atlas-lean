# Circuit depth of a quantum state

The circuit depth of an `n`-qubit state `ρ` is the
least `d` such that `ρ = Tr_anc (U (|0⟩⟨0|^{⊗(n+a)}) U†)` for some number `a` of ancilla qubits
and some circuit `U` of depth `d` made of arbitrary two-qubit gates, with no geometric locality
assumed, as for a state prepared in a given depth. When no such `d` exists, the value is `0`.
Anshu, Breuckmann and Nirkhe, after Freedman and Hastings, define the circuit depth of quantum
states on `n` qubits; the value `0` is a convention beyond them.
