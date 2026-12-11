# Generator

The generator of the first-order kinetics with rates `k`, where `k i j` is the rate of `i → j`:
the matrix whose off-diagonal entry `(i, j)` is `k j i` and whose diagonal entry `(i, i)` is
`-∑ l, k i l` (the sum includes `l = i`). It acts on concentration columns, so when every `k i i` is
`0` (as `epistasis_propagation` assumes), `generator k *ᵥ S` is the vector of rates of change of the
concentrations `S`.
