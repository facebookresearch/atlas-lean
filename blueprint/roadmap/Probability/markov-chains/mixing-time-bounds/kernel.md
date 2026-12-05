# Kernel

An entry of the lazy switch chain: one half of the identity plus the proposal count
divided by `12 * (n.choose 4)`, where `n` is the number of vertices. If `n < 4`, division
by zero makes the proposal term zero; the entry formula is not a probability kernel then.
