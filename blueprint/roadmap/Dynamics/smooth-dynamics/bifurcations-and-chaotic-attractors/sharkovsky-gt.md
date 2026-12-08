# Sharkovsky GT

The Sharkovsky order `≻_S` on the positive integers: `sharkovskyGT m n` means
`m ≻_S n`, i.e. `m` precedes `n`. Writing `m = 2^a * u` and `n = 2^b * v` with
`u` and `v` odd, `m ≻_S n` holds when both odd parts exceed `1` and `(a, u)`
precedes `(b, v)` lexicographically (the odd integers greater than `1` first,
then `2`, `4`, … times them); when `u > 1 = v` (the odd-part block precedes the
pure powers of `2`); or when `u = v = 1` and `b < a` (the pure powers of `2` in
descending order, ending with `1`).

## Sources

- A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the line into itself", _Ukrainskiĭ Mat. Zh._ 16 (1964), no. 1, 61–71; English translation in _International Journal of Bifurcation and Chaos_ 5 (1995), 1263–1273, https://doi.org/10.1142/S0218127495000934. K. Burns and B. Hasselblatt, "The Sharkovsky Theorem: A Natural Direct Proof", _American Mathematical Monthly_ 118 (2011), no. 3, 229–244, Section 1, https://doi.org/10.4169/amer.math.monthly.118.03.229.
