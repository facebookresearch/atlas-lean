# Can a fully composable scheme be modified into a circular-secure one?

Micciancio poses Conjecture 1: “Any fully composable homomorphic encryption scheme can be modified into a circular secure one.” The input property requires evaluation to commute with decryption on decryptable ciphertexts. The target security property asks that the ordinary chosen-plaintext challenge remain secure when the public key also supplies an encryption of the encoded secret key. The output scheme may differ from the input, but must depend on it.

The conjecture concerns a transformation, not the stronger assertion that the input scheme is *already* circular-secure. Micciancio poses it as an open question in 2025; the bootstrapping theorem goes in the opposite direction. This records the question in that source, not a claim about its subsequent status.

## Depends on

- [Full composability on decryptable ciphertexts](full-composability.md)
- [Circular IND-CPA security for a key encoding](encoded-key-circular-security.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §6, Conjecture 1 and the paragraph following it, p. 22.
