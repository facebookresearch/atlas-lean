# Fully composable homomorphic encryption

Can the ability to compose encrypted computations be used to construct a circular-secure encryption scheme? Micciancio distinguishes this question from Gentry's bootstrapping construction, which starts with an encryption of the secret key already available. This distinction matters because publishing such an encryption is a security assumption, whereas correctly evaluating a function on ciphertexts is a correctness property.

An affirmative answer to the conjecture would give an efficient transformation from any eligible fully composable scheme to a possibly different scheme, together with a reduction proving that the output is circular-secure.

- [Public evaluation on ciphertexts](public-evaluation.md)
- [Homomorphic correctness on fresh encryptions](fresh-input-correctness.md)
- [Full composability on decryptable ciphertexts](full-composability.md)
- [Full composability implies correctness on fresh encryptions in the perfect case](fresh-correctness-from-composability.md)
- [Circular IND-CPA security for a key encoding](encoded-key-circular-security.md)
- [Bootstrapped evaluation on an encrypted key encoding](bootstrapped-evaluation.md) — the evaluator interface to specify
- [Full composability of bootstrapping in the perfect-correctness case](bootstrapping-correctness.md)
- [Security of bootstrapping with an encrypted key encoding](bootstrapping-security.md)
- [Can a fully composable scheme be modified into a circular-secure one?](converse-question.md)

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §§2–4 and §6, Conjecture 1.
