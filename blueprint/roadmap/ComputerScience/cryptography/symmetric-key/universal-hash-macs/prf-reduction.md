# The PRF adversary `B_F`

**The PRF adversary `B_F`** (Boneh and Shoup, proof of Theorem 7.9, Games 0 and 1). Let
`forge` be a forger against the Carter–Wegman MAC with coins in `S`, and `Q` a query budget. With
coins `(k₁, s, ρ)`, a hash key, the forger's coins and `Q` randomizers, and oracle access to a
function `O : R → T`, the adversary runs `forge s` and answers its `i`-th tagging query `m` by
querying `O` at `ρᵢ` and returning `(ρᵢ, H(k₁, m) + O(ρᵢ))`. When the forger outputs
`(m, (r, v))`, it queries `O` at `r` and outputs `true` exactly when `v = H(k₁, m) + O(r)` and
`(m, (r, v))` is not among the signed pairs. A forger that asks more than `Q` tagging queries is
stopped, and the output is `false`.
