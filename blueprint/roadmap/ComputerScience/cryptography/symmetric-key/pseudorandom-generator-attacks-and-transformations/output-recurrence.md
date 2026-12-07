# Linear feedback shift register recurrence

For an `n`-bit state
`(bₙ₋₁, …, b₀)` with taps in `{0, …, n - 1}`, each clock outputs the current `b₀`
computes `b = ∑ v ∈ taps, bᵥ` by XOR, and shifts to `(b, bₙ₋₁, …, b₁)`.
Its output stream satisfies `yᵢ₊ₙ = ∑ v ∈ taps, yᵢ₊ᵥ`.
The generator is the length-`ℓ` prefix of this stream, so the recurrence applies
within that prefix whenever `i + n < ℓ`. The hypothesis `0 < n` makes `b₀`
available; no restriction is imposed on the taps or seed.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023; J. L. Massey, “Shift-Register Synthesis and BCH Decoding”, IEEE Transactions on Information Theory 15(1), 1969.
