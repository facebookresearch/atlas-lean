# The difference adversary `B_H`

**The difference adversary `B_H`** (Boneh and Shoup, proof of Theorem 7.10). For a forger `A`
against a MAC on message–nonce pairs and a default triple `d`, `B_H` draws `A`'s coins and runs
`A`, answering each tagging query with a fresh uniform tag in `T`, which depends on no key. On
the forgery `((m, ν), v)` and the answered queries `((mⱼ, νⱼ), vⱼ)`, in order, it outputs
`dufTriple d` of the run, read with the nonces as randomizers: the triple `(mⱼ, m, vⱼ - v)` for
the first answered query with `νⱼ = ν` and `mⱼ ≠ m`, or `d` if there is none. This is the law of
its output, an adversary of the key-blind difference experiment
`UniversalHashing.differenceGame`.
