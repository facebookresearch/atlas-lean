# Closed form of `H_xpoly`

**Closed form of `H_xpoly`** (Boneh and Shoup, equation (7.23)). For a key `k` and a message
`m` of length `v`, `xpolyHash k m = k ^ (v + 1) + ∑ m[i] * k ^ (v - i)`, the sum over the
positions `i = 0, …, v - 1`; the first entry carries `k ^ v` and the last carries `k`.
