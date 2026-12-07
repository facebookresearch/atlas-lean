# CBC-MAC and its length-prepended variant

For a keyed function `F` on `n`-bit blocks,
raw CBC-MAC is `cbcMacList (F k) m`: start at the zero block, update the accumulator by
`tⱼ = F k (tⱼ₋₁ + mⱼ)`, and return the final accumulator. Addition on `CBCMACBlock n` is XOR.
The length-prepended scheme applies this same raw construction to `encodeLength m.length :: m`,
encoding the original block count. A single `n`-bit length block requires a bounded domain;
here messages have fewer than `2 ^ n` blocks, and `encodeLength` is injective on that range.
Tags are deterministic, verification recomputes the tag, and key generation is `gen`.
The construction accepts any keyed function, including a PRF; no security bound is asserted.

## Sources

- M. Bellare, J. Kilian and P. Rogaway, *The Security of the Cipher Block Chaining Message Authentication Code*, JCSS 61(3), 2000; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
