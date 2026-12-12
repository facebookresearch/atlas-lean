# Public Code

A public concatenated code with a bounded decoder: an outer Reed–Solomon code of length `n₁`
and dimension `rsDimension` over `F` at distinct evaluation points; an inner code, an injective
additive map from `F` onto a Reed–Muller code `RM(rmOrder, rmDimension)` whose coordinates are
repeated `repetitions` times (`repetitions = 1` gives the ordinary Reed–Muller code); a generator
matrix of their concatenation; and a decoder that returns `m` from every codeword of `m` plus an
error of Hamming weight at most `radius`, computed by a NAND circuit with at most `decoderBudget`
gates.
