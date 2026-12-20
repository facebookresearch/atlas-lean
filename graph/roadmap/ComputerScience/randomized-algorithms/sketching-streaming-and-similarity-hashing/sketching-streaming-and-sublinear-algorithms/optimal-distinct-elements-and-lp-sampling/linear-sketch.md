# Linear sketch

Let `S` be a commutative ring. Each seed `r` specifies a `k × n` matrix `Aᵣ`
over `S`, with no restriction on `k`. For every signed-update stream whose integer frequency
coordinates stay between `−M` and `M` at every prefix, let `x` be its final frequency vector, viewed
in `S`. The final `s`-bit state is `encode(Aᵣ x)`, and decoding that state with `r` returns `Aᵣ x`.
The seed is supplied separately from those `s` bits. Jowhari, Sağlam and Tardos (PODS 2011,
arXiv:1012.4889, §1, Notation) describe real linear maps, use polynomially bounded integer entries
for space accounting, and count stored randomness in the standard space bound.
