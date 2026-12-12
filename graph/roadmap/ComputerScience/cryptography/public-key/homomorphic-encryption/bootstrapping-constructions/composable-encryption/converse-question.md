# Can a fully composable scheme be modified into a circular-secure one?

Micciancio poses Conjecture 1: “Any fully composable homomorphic encryption scheme can be modified into a circular secure one.” The input property requires evaluation to commute with decryption on decryptable ciphertexts. The target security property asks that the ordinary chosen-plaintext challenge remain secure when the public key also supplies an encryption of the encoded secret key. The output scheme may differ from the input, but must depend on it.

## What would settle the conjecture

An affirmative resolution would give an efficient transformation for an arbitrary eligible input scheme and prove circular security for the transformed scheme. Proving that each input scheme is *already* circular-secure would be stronger; Micciancio explicitly distinguishes that assertion from the conjecture. The 2025 article poses the transformation as an open question, not as a consequence of its bootstrapping theorem. This records the question in that source, not a claim about its subsequent status.

## Depends on

- [Full composability on decryptable ciphertexts](full-composability.md)
- [Circular IND-CPA security for a key encoding](encoded-key-circular-security.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §6, Conjecture 1 and the paragraph following it, p. 22.
