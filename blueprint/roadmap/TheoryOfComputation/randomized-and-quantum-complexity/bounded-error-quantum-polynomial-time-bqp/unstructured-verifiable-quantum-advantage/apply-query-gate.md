# Apply Query Gate

The oracle acts linearly on amplitudes by the basis permutation
`|length, address, b⟩ ↦ |length, address, b XOR H(address.take length)⟩`.
An out-of-range length leaves the basis state unchanged.
