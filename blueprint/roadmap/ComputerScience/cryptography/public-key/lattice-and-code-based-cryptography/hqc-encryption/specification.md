# Specification

An HQC-PKE specification: a scheme whose key generation is `keyGeneration`, whose encryption of
`m` encrypts the codeword of `m` with `encryption`, and whose decryption decodes
`v - trunc(u * y)`; together with the received-word identity
`v - trunc(u * y) = m G + trunc(x r₂ - r₁ y + e)` and the parities of the three syndromes
`x + h y`, `r₁ + h r₂` and `s r₂ + e` for fixed-weight `x, y, r₁, r₂, e`.
