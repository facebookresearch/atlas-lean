# Circuit depth of a quantum state

The circuit depth of an `n`-qubit state `ρ` is the
least `d` such that `ρ = Tr_anc (U (|0⟩⟨0|^{⊗(n+a)}) U†)` for some number `a` of ancilla qubits
and some circuit `U` of depth `d` made of arbitrary two-qubit gates, with no geometric locality
assumed (`IsPreparedInDepth`). When no such `d` exists, the value is `0`.
