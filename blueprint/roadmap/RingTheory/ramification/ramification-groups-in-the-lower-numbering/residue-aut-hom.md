# The residue action

For a group `G` acting on a local ring `B` by ring automorphisms
fixing the image of `A`, and an ideal `p` of `A` under `𝔪_B`, `residueAutHom G p σ` is the
`(A ⧸ p)`-algebra automorphism of the residue ring `B ⧸ 𝔪_B` induced by `σ`. It is Mathlib's
`Ideal.Quotient.stabilizerHom` composed with the identification of `G` with the stabilizer of
`𝔪_B`.
