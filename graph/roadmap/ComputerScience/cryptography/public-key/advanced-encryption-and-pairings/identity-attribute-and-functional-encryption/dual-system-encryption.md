# Waters dual system encryption

Waters introduced dual system encryption and used it to obtain fully secure identity-based encryption with short parameters under the decisional linear and decisional bilinear Diffie–Hellman assumptions in prime-order groups.

**Theorem (Waters, 2009).** Let $G, G_T$ be groups of prime order $p$ with a non-degenerate bilinear map $e : G \times G \to G_T$, and let identities lie in $\mathbb{Z}_p$. Waters' identity-based encryption scheme has public parameters, master keys, private keys and ciphertexts each consisting of a constant number of elements of $G$, $G_T$ and $\mathbb{Z}_p$, independent of the identity length. Decryption is correct except when the random tags of key and ciphertext coincide, which happens with probability $1/p$. The scheme is fully (adaptively) IND-ID-CPA secure, against probabilistic polynomial-time adversaries making any polynomial number of private-key queries, under the decisional linear (DLIN) assumption in $G$ and the decisional bilinear Diffie–Hellman (DBDH) assumption; the security reduction loses a factor linear in the number of key queries. The same technique yields fully secure hierarchical identity-based encryption under the same assumptions.

## Expansion

Dual system encryption introduces semi-functional ciphertexts and semi-functional keys, which are never used in the real system. Private keys and ciphertexts carry tags in $\mathbb{Z}_p$, and decryption requires the ciphertext tag to differ from the key tag (it divides by their difference). If the tags are equal, decryption aborts. In the real scheme the tags are uniform and independent, so this decryption failure occurs with probability $1/p$, which is negligible. For distinct tags, a semi-functional key decrypts normal ciphertexts and a normal key decrypts semi-functional ciphertexts, but a semi-functional key fails to decrypt a semi-functional ciphertext.

The proof is a hybrid argument. The first transition replaces the challenge ciphertext of the real game by a semi-functional one, using DLIN. The next transitions replace the private keys by semi-functional keys one at a time, in the order in which they are requested, each using DLIN. In the final transition, with all keys and the challenge semi-functional, the encrypted message is replaced by a random element using DBDH, after which the adversary's advantage is zero. Each simulator answers all key requests itself, which costs a polynomial overhead in running time. The source accounts for any statistical bad events, such as unwanted tag coincidences, in these transitions. The key point is that the simulator for the step that switches the $k$-th key answers every key request itself, so no partitioning of the identity space is needed. The danger is that it could try to classify the $k$-th key on its own. Let $\mathrm{ID}_k$ be the identity of the $k$-th extraction request. The simulator could form a hypothetical semi-functional ciphertext for $\mathrm{ID}_k$ and test whether the $k$-th key decrypts it, but it can form such a ciphertext only with tag equal to the tag of the $k$-th key, so this test decryption aborts whether that key is normal or semi-functional and reveals nothing about which case holds. This diagnostic ciphertext for $\mathrm{ID}_k$ is not the actual challenge ciphertext of the game. The actual challenge is for the challenge identity $\mathrm{ID}^*$, which differs from every extracted identity, including $\mathrm{ID}_k$, and the proof does not set the actual challenge tag equal to the $k$-th key tag. The hybrid argument accounts for the negligible probability of equal tags elsewhere.

Key unstated prerequisites needed before this node is ready for formalization:

- Full (adaptive) IND-ID-CPA security for identity-based encryption.
- The decisional linear and decisional bilinear Diffie–Hellman assumptions in prime-order groups.
- Semi-functional keys and ciphertexts with tags, the equal-tag decryption failure, and hybrid arguments over key queries.

## Depends on

- [Identity-based encryption and its security notions](../../chosen-ciphertext-security/public-key-encryption-notions-and-relations/identity-based-encryption.md)
- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)

## Proof depends on

- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)

## Sources

- B. Waters, "Dual system encryption: realizing fully secure IBE and HIBE under simple assumptions", Advances in Cryptology – CRYPTO 2009, LNCS 5677, 619–636, [https://doi.org/10.1007/978-3-642-03356-8_36](https://doi.org/10.1007/978-3-642-03356-8_36) (abstract and main security theorems: fully secure IBE and HIBE under DLIN and DBDH with constant-size IBE parameters, and the dual-system hybrid proof).
- S. C. Ramanna, S. Chatterjee and P. Sarkar, "Variants of Waters' dual system primitives using asymmetric pairings", Public Key Cryptography – PKC 2012, LNCS 7293, 298–315, [https://doi.org/10.1007/978-3-642-30057-8_18](https://doi.org/10.1007/978-3-642-30057-8_18) (§3: account of Waters' tag mechanism, with decryption requiring distinct tags, and the diagnostic semi-functional ciphertext for the identity of the $k$-th extraction request, which the reduction can form only with the $k$-th key's tag, so that the test fails in either case).
