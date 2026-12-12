# Lossy trapdoor functions and chosen-ciphertext security

Peikert and Waters introduced lossy trapdoor functions, constructed them from DDH and from LWE, and used them to obtain trapdoor functions, collision-resistant hashing, oblivious transfer and CCA-secure encryption.

**Theorem (Peikert–Waters, 2011).** A collection of $(n, k)$-lossy trapdoor functions consists of two efficiently samplable modes for functions $f : \{0,1\}^n \to \{0,1\}^*$: an injective mode, sampled together with a trapdoor that allows inversion, and a lossy mode, in which every function has image size at most $2^{n-k}$; the descriptions of the two modes are computationally indistinguishable. (a) If the decisional Diffie–Hellman assumption holds in a group of prime order, or if learning with errors is hard, then lossy trapdoor functions with $k = n - o(n)$ (respectively $k = \Omega(n)$) exist. (b) Any collection of lossy trapdoor functions whose lossiness $k$ is sufficiently large relative to $n$ (as quantified in the source) yields, via black-box constructions, injective trapdoor functions, collision-resistant hash functions, $1$-out-of-$2$ oblivious transfer, and an IND-CCA2 secure public-key encryption scheme in the standard model.

## Expansion

For DDH, a function is described by an encryption under ElGamal of an $n \times n$ matrix $M$ (identity in injective mode, zero in lossy mode); evaluation on $x$ computes encryptions of $Mx$, and the lossy mode reveals only a group element per row. For CCA security, combine an all-but-one lossy trapdoor family with a one-time signature: the challenge is lossy on the tag of the challenge ciphertext and injective on every other tag, so decryption queries can be answered while the challenge loses information about the message, which the leftover hash lemma turns into indistinguishability.

Key unstated prerequisites needed before this node is ready for formalization:

- Trapdoor functions and the DDH or LWE assumptions.
- All-but-one lossy trapdoor functions and strongly unforgeable one-time signatures.
- The leftover hash lemma for extracting from lossy outputs.

## Depends on

- [Trapdoor permutations](../hardness-assumptions/trapdoor-permutations.md)
- [Chosen-ciphertext security implies chosen-plaintext security](public-key-encryption-notions-and-relations/cca-implies-cpa.md)

## Proof depends on

- [Trapdoor permutations](../hardness-assumptions/trapdoor-permutations.md)

## Sources

- C. Peikert and B. Waters, "Lossy Trapdoor Functions and Their Applications", SIAM J. Comput. 40(6) (2011), 1803–1844, [https://doi.org/10.1137/080733954](https://doi.org/10.1137/080733954) (main theorems on constructions and applications of lossy trapdoor functions).
