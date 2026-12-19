# Proxy re-encryption (PRE) and unidirectional CPA security

A proxy re-encryption (PRE) scheme allows a delegator with key pair $(\mathrm{pk}_A, \mathrm{sk}_A)$ to issue a re-encryption key $\mathrm{rk}_{A \to B}$ enabling a semi-trusted proxy to transform ciphertexts under $\mathrm{pk}_A$ into ciphertexts decryptable under $\mathrm{sk}_B$ without learning the underlying plaintext.

A **proxy re-encryption (PRE)** scheme consists of five PPT algorithms $(\mathsf{KeyGen}, \mathsf{ReKeyGen}, \mathsf{Enc}, \mathsf{ReEnc}, \mathsf{Dec})$:

1. $\mathsf{KeyGen}(1^\lambda) \to (\mathrm{pk}, \mathrm{sk})$: generates a user's key pair.
2. $\mathsf{ReKeyGen}(\mathrm{sk}_A, \mathrm{pk}_B) \to \mathrm{rk}_{A \to B}$ (unidirectional, non-interactive; bidirectional schemes take both $\mathrm{sk}_A$ and $\mathrm{sk}_B$): produces a re-encryption key from delegator $A$ to delegatee $B$.
3. $\mathsf{Enc}(\mathrm{pk}_A, m) \to c_A$: encrypts $m$ under $\mathrm{pk}_A$.
4. $\mathsf{ReEnc}(\mathrm{rk}_{A \to B}, c_A) \to c_B$: transforms a ciphertext under $\mathrm{pk}_A$ into a ciphertext $c_B$ decryptable by $\mathrm{sk}_B$.
5. $\mathsf{Dec}(\mathrm{sk}, c) \to m$: decrypts either original or re-encrypted ciphertexts.

A PRE scheme is **single-hop** if re-encrypted ciphertexts cannot be re-encrypted further (and **multi-hop** if they can), **unidirectional** if $\mathrm{rk}_{A \to B}$ does not enable re-encryption from $B$ to $A$, and **collusion-resistant** if a dishonest proxy colluding with $B$ (holding $\mathrm{rk}_{A \to B}$ and $\mathrm{sk}_B$) cannot recover $\mathrm{sk}_A$. Standard **PRE-IND-CPA security** guarantees semantic security of challenge ciphertexts under an honest key $\mathrm{pk}_{i^*}$ even when the adversary obtains re-encryption keys among all honest users and (for non-trivial delegation graphs) from corrupted users into honest users, without creating a delegation path from $i^*$ to a corrupted user.

## Depends on

- [Bilinear groups](../../public-key/advanced-encryption-and-pairings/bilinear-groups.md)

## Proof depends on

None.

## Sources

- G. Ateniese, K. Fu, M. Green, and S. Hohenberger, "Improved proxy re-encryption schemes with applications to secure distributed storage", *ACM Transactions on Information and System Security* **9** (2006), 1–30, [doi:10.1145/1127345.1127346](https://doi.org/10.1145/1127345.1127346), Section 2.
- C. Gentry, "Key-homomorphic PRF and lattice-based proxy re-encryption" / E. Kirshanova, "Proxy re-encryption from lattices", in *PKC 2014*, Lecture Notes in Computer Science 8383, Springer, 2014, pp. 77–94, [doi:10.1007/978-3-642-54631-0_5](https://doi.org/10.1007/978-3-642-54631-0_5).
