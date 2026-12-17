# The multi-query UHF adversary of Theorem 7.7

**The multi-query UHF adversary of Theorem 7.7** (Boneh and Shoup, `B'_H` in the proof of
Theorem 7.7). From a distinguisher `D` with coins in `S` and a number `Q`, it has coins
`(t, s) ∈ (Fin Q → T) × S`: it runs `D` on `s` against a random function sampled lazily from the
tape `t`, which answers a repeated query as before and a new query asked as the `n`-th query with
`t n` (`OracleComp.runLazy`), and outputs the list of `D`'s queries, or the empty list if the tape
runs out. It never uses a hash key.
