# Opening verification

For a generator from `n` bits to `3 * n` bits and a fixed mask
`R`, the claimed bit `b` and seed `s` open `c` exactly when `c = G s` for `b = false`, or
`c = G s` XOR `R` for `b = true`.
