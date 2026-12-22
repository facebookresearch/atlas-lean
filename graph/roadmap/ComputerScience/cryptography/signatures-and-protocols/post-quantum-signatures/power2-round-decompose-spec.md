# Joint rounding with an admissible Decompose radix

Fix a positive integer `q` and a positive even
`α = 2 * γ₂` dividing `q - 1` with `2 * α < q` throughout. Use the
canonical representative `r.val` in `[0, q)`. Power2Round reconstructs it with radix `2 ^ d`
and a low part in `(-2 ^ d / 2, 2 ^ d / 2]`, choosing the positive endpoint on a tie.
The doubled bound below is the interval `(-2 ^ (d - 1), 2 ^ (d - 1)]` for positive `d`
and also describes the existing width-zero operation.

For a positive even divisor `α = 2 * γ₂` of `q - 1` with `2 * α < q`, preliminary
Decompose parts reconstruct `r.val` with low part in `(-γ₂, γ₂]`. If their multiple is
`q - 1`, the output is `(0, lo - 1)`; otherwise it is `(hi, lo)`. HighBits and LowBits
are the output's first and second projections. HighBits lies in `[0, (q - 1) / α)`;
after correction LowBits lies in `[-γ₂, γ₂]`, and reconstruction holds modulo `q`.

Both operations act coefficientwise on polynomials and vectors. Here `R_q` is the
standardized ring `ZMod q[X] / (X ^ 256 + 1)`, represented by `AdjoinRoot`; coefficients
are read from canonical remainders, and vectors have arbitrary natural length `k`.
Projecting each output pair gives coefficientwise HighBits and LowBits.

## Sources

- Léo Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*, IACR Transactions on Cryptographic Hardware and Embedded Systems, 2018(1), §2.4, https://doi.org/10.13154/tches.v2018.i1.238-268; National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature Standard*, FIPS 204 (2024), §7.4, Algorithms 35–38, https://doi.org/10.6028/NIST.FIPS.204.

The sources take $q$ to be an odd prime ($q$ odd already follows from $2 \mid \alpha \mid q - 1$ and $2\alpha < q$); the version without primality of $q$ is derived here.
