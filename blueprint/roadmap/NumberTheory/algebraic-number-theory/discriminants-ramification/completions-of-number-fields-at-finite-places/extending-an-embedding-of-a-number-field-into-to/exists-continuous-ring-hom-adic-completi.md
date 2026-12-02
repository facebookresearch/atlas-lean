# Extension of an embedding into `ℚ̄_ℓ` to a completion

For a number field `K`, a prime `ℓ`
and a ring homomorphism `ι : K →+* PadicAlgCl ℓ`, there are a height one prime `v` of `𝓞 K` and a
continuous ring homomorphism `e` from the completion of `K` at `v` to `PadicAlgCl ℓ` that extends
`ι` and whose range is the closure of the range of `ι`. One can take
`v = NumberField.PadicAlgClEmbedding.maximalIdeal ι` and
`e = NumberField.PadicAlgClEmbedding.completionEmbedding ι`.
