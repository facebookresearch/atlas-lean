# Bitwise encryption preserves CPA security with an ℓ-factor loss

The scheme
`bitwiseScheme (E n) (ℓ n)` encrypts each bit independently under the same public key. For every
word adversary `A`, its CPA advantage is at most `ℓ n` times that of
`directBitwiseReduction (encR n) (ρ n) A` against the single-bit scheme.

Encryption is represented by an algorithm `encR` and a coin law `ρ` independent of the key and
message. For the asymptotic consequence, word lengths are eventually polynomially bounded, and the
admissible class of single-bit adversary families contains the direct reductions of all admissible
word adversary families; then CPA security of the single-bit scheme against the admissible
single-bit adversaries implies CPA security of the bitwise scheme against the admissible word
adversaries. Adversary and encryption coin types are nonempty.

## Sources

- S. Goldwasser and S. Micali, "Probabilistic Encryption", Journal of Computer and System Sciences 28(2), 1984; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press, 2020, the hybrid argument extending single-bit public-key encryption to messages.
