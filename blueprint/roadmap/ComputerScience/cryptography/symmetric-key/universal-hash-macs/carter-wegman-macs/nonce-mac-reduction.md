# A forger run through a PRF oracle

**A forger run through a PRF oracle** (Boneh and Shoup, proof of Theorem 7.10). For a hash key
`k₁` and a list `log` of tagged message–nonce pairs, it runs the forger and answers a tagging
query `(m, ν)` by querying its oracle `O : N → T` at `ν` and returning `H(k₁, m) + O(ν)`,
adding the tagged pair to the front of `log`. When the forger outputs `((m, ν), t)`, it queries
`O` at `ν` and outputs `true` exactly when `t = H(k₁, m) + O(ν)` and `((m, ν), t)` is not in
`log`.
