# Le expected Hamming Dist

Let `x` be uniform on the `n`-bit cube and draw one word `y` from `G x`.
If `G` is `(ε, δ)`-differentially private for one-coordinate replacement,
the expected Hamming distance between `x` and `y` is at least `n * (1 - δ) / (1 + exp ε)`.
