# Closed form of the polynomial hash

**Closed form of the polynomial hash** (Boneh and Shoup, equation (7.3)). For a key `k` and a
message `m` of length `v`, `polyHash k m = k ^ v + ∑ m[i] * k ^ (v - 1 - i)`, the sum over the
positions `i = 0, …, v - 1`; the first entry carries `k ^ (v - 1)` and the last carries `1`.
