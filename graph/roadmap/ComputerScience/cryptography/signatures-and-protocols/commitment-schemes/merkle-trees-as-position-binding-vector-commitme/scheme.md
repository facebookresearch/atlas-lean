# Scheme

The **Merkle vector commitment** with node hash `H` for vectors of `n` leaves: commit to the
Merkle root of `T 0, …, T (n - 1)`, prove position `i` with the authentication path of leaf `i`,
and verify a claimed leaf with the Merkle verifier for `n` leaves, rejecting the commitment
`none`.
