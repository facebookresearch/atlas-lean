# The difference adversary `B_H`

**The difference adversary `B_H`** (Boneh and Shoup, proof of Theorem 7.9). For a forger `A`
against a MAC with tags in `R × T` and a default triple `d`, `B_H` draws `A`'s coins and runs `A`,
answering each tagging query with a fresh uniform pair `(rᵢ, vᵢ) ∈ R × T`. On the forgery and the
list of answered queries it outputs `dufTriple d`. This is the law of its output, an adversary of
the key-blind difference experiment `UniversalHashing.differenceGame`; `B_H` uses no hash key.
