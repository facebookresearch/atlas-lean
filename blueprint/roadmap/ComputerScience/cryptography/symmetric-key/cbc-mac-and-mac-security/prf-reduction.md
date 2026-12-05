# The PRF adversary of Theorem 7.7

**The PRF adversary of Theorem 7.7** (Boneh and Shoup, `B_F` in the proof of Theorem 7.7).
From a distinguisher `D` for keyed functions on `M`, with coins in `S`, it has coins
`(k₁, s) ∈ K_H × S`: it runs `D` on `s`, replaces each query `m` by the query `H(k₁, m)` to its
own oracle and hands the answer to `D` unchanged (`OracleComp.reindex`).
