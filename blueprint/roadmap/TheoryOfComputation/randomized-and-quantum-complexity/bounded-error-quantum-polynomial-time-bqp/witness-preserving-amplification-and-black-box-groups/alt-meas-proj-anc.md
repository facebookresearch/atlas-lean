# Input and ancilla projector of a fixed verifier

For an input `x`, `m` witness qubits
and `a` ancilla qubits, this is `E E†` for the witness embedding `E = witnessEmbedding x m a`,
which sends a witness `w` to `|x⟩|w⟩|0^a⟩`. On the full register of `|x| + m + a` qubits it is
`|x⟩⟨x| ⊗ I_W ⊗ |0^a⟩⟨0^a|`: the projector onto the states whose input register is in `|x⟩`
and whose ancillas are all zero. For an empty input it is `I_W ⊗ |0^a⟩⟨0^a|`.
