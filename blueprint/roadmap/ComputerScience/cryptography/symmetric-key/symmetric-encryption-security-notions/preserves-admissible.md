# Admissibility preservation

**Admissibility preservation** for a private-key scheme `S` whose ciphertexts are messages and
a predicate `Adm` on challenge pairs: for every key `k` in the support of `Gen` and every pair
`(m₀, m₁)` with `Adm m₀ m₁`, every ciphertext of `m₀` under `k` and every ciphertext of `m₁` under
`k` (in the supports of `Enc_k(m₀)` and `Enc_k(m₁)`) form an `Adm` pair.
