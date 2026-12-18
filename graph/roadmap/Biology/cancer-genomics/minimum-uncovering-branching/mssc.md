# MSSC

The **multi-state sum condition** (MSSC): for every sample `p` and every vertex `v`
(every character–state pair `(c, i)`, the root `(c, 0)` included), the cumulative frequencies
of the children of `v` sum to at most that of `v`:
`f⁺_p(D_v) - ∑_{w ∈ δ(v)} f⁺_p(D_w) ≥ 0`.

## Sources

- arXiv:1604.02605, Section 3.2, Theorem 1.
