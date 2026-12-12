# No black-box identity-based encryption from trapdoor permutations

Boneh, Papakonstantinou, Rackoff, Vahlis and Waters proved that identity-based encryption with a large identity space cannot be built from trapdoor permutations in a black-box way.

**Theorem (Boneh–Papakonstantinou–Rackoff–Vahlis–Waters, 2008).** Consider identity-based encryption schemes with identity space $\{0,1\}^n$ whose setup, key-extraction, encryption and decryption algorithms are oracle algorithms making at most a polynomial number of queries to a trapdoor permutation oracle. Relative to a random trapdoor permutation oracle, trapdoor permutations exist (they are one-way against adversaries making polynomially many oracle queries), but for every such identity-based encryption scheme there is an adversary that makes polynomially many oracle queries and polynomially many key-extraction queries and breaks the IND-ID-CPA security of the scheme with non-negligible advantage, the adversary being otherwise computationally unbounded. Consequently there is no fully black-box construction of IBE with an exponentially large identity space from trapdoor permutations. The size of the identity space matters: for a polynomial number of identities, IBE is obtained trivially from any public-key encryption scheme by listing one public key per identity in the master public key.

## Expansion

The attack exploits that the master public key, generated with polynomially many oracle queries, cannot encode independent keys for exponentially many identities. The adversary requests keys for polynomially many random identities and observes which oracle queries decryption with those keys makes; using its unbounded computation, it then finds a consistent explanation of the master key and the oracle queries relevant to setup, and shows, by a compression argument, that with good probability it learns enough about the oracle queries that the challenge identity's decryption depends on to decrypt the challenge ciphertext. The core of the proof is showing that the polynomially many oracle answers encoded in setup cannot simultaneously protect all identities. The paper also proves a related separation of IBE from chosen-ciphertext-secure public-key encryption, relative to a different oracle.

Key unstated prerequisites needed before this node is ready for formalization:

- Fully black-box constructions and oracle separations, with query-bounded but computationally unbounded adversaries.
- Random trapdoor permutation oracles and their one-wayness against query-bounded adversaries.
- The IND-ID-CPA game with key-extraction queries, and the role of the identity-space size.

## Depends on

- [Black-box constructions and oracle separations](../../public-key/hardness-assumptions/black-box-constructions-and-oracle-separations.md)
- [Trapdoor permutations](../../public-key/hardness-assumptions/trapdoor-permutations.md)
- [Identity-based encryption and its security notions](../../public-key/chosen-ciphertext-security/public-key-encryption-notions-and-relations/identity-based-encryption.md)

## Proof depends on

- [Black-box constructions and oracle separations](../../public-key/hardness-assumptions/black-box-constructions-and-oracle-separations.md)
- [Trapdoor permutations](../../public-key/hardness-assumptions/trapdoor-permutations.md)

## Sources

- D. Boneh, P. Papakonstantinou, C. Rackoff, Y. Vahlis and B. Waters, "On the Impossibility of Basing Identity Based Encryption on Trapdoor Permutations", Proc. 49th IEEE FOCS (2008), 283–292, [https://doi.org/10.1109/focs.2008.67](https://doi.org/10.1109/focs.2008.67) (the main theorem separating IBE from trapdoor permutations, with the discussion of small identity spaces).
