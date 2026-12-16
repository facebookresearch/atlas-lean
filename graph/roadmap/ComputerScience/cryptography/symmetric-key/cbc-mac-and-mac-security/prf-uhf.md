# PRF(UHF) composition

**PRF(UHF) composition** (Boneh and Shoup, equation (7.18)). For a keyed hash function
`H : K_H → M → X` and a keyed function `F : K_F → X → T`, the composition has keys
`(k₁, k₂) ∈ K_H × K_F` and maps a message `m` to `F(k₂, H(k₁, m))`.
