# The PRF adversary `B_F`

**The PRF adversary `B_F`** (Boneh and Shoup, proof of Theorem 7.10). With coins `(k₁, s)`, a
hash key and the forger's coins, and oracle access to a function `O : N → T`, it runs `forge s`
through `nonceMacReduction` from the empty log: it answers each tagging query `(m, ν)` with
`H(k₁, m) + O(ν)` and checks the forgery with one more query. It samples no randomizers, as the
forger supplies the nonces.
