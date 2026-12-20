# Naor–Yung and Sahai theorem: generic IND-CCA encryption from IND-CPA and NIZK

Chosen-ciphertext security (both non-adaptive IND-CCA1 and adaptive IND-CCA2) can be constructed generically in the standard model from any IND-CPA public-key encryption scheme combined with adaptive Non-Interactive Zero-Knowledge proofs.

**Theorem (Naor and Yung, 1990; Sahai, 1999).**

1. (**Naor–Yung non-adaptive IND-CCA1**) Given any IND-CPA public-key encryption scheme and any adaptive (single-theorem) NIZK proof system for $\mathsf{NP}$, the double-encryption scheme—publishing two independent public keys $(pk_1, pk_2)$ and a CRS $\sigma$, encrypting $m$ as $(E_{pk_1}(m; r_1), E_{pk_2}(m; r_2), \pi)$ where $\pi$ is an NIZK proof that both ciphertexts encrypt the same plaintext—is non-adaptively IND-CCA1 secure (decryption queries are permitted only before the challenge ciphertext; adaptive single-challenge security is a distinct notion).
2. (**Sahai adaptive IND-CCA2**) Replacing the NIZK proof in the Naor–Yung double-encryption scheme with a *one-time simulation-sound* adaptive NIZK proof system for $\mathsf{NP}$ (meaning no PPT adversary, even after seeing one simulated proof $\pi^*$ on a false statement, can forge an accepting proof $\pi \neq \pi^*$ for any false statement) yields an adaptively IND-CCA2 secure public-key encryption scheme.

## Depends on

- [Public-key eavesdropping experiment](../../security-games/generic-security-games/pub-cpa-game.md)
- [1CCA security of public-key encryption](public-key-encryption-notions-and-relations/one-cca-security.md)

## Proof depends on

None.

## Expansion

Share the planned definition page for NIZK proof systems in the Common Reference String model (with [the BFM/FLS NIZK theorem](../../signatures-and-protocols/zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/bfm-fls-nizk-for-np.md)), and add a planned definition page for one-time simulation-sound adaptive NIZK proof systems (reusing the non-adaptive CCA variant in [1CCA security](public-key-encryption-notions-and-relations/one-cca-security.md)). Prove the Naor–Yung / Sahai hybrid reduction: (1) replace the real CRS and challenge proof $\pi^*$ with a simulated CRS and simulated proof (indistinguishable by adaptive NIZK zero knowledge); (2) switch the decryption oracle from $sk_1$ to $sk_2$ (identical on all valid ciphertexts except with negligible probability, by adaptive soundness for IND-CCA1 and one-time simulation soundness for IND-CCA2); (3) replace $E_{pk_1}(m_b; r_1)$ in the challenge ciphertext by $E_{pk_1}(0; r_1)$ via [IND-CPA security](../../security-games/generic-security-games/pub-cpa-game.md) while answering decryption queries with $sk_2$; and (4) switch decryption back to $sk_1$ and replace $E_{pk_2}(m_b; r_2)$ via IND-CPA security of $pk_2$. Combining Sahai's construction of simulation-sound NIZK with [BFM/FLS](../../signatures-and-protocols/zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/bfm-fls-nizk-for-np.md) yields the corollary that enhanced trapdoor permutations imply IND-CCA2 encryption (Goldreich, 2004, §5.4.4; independently achieved via Dolev, Dwork, and Naor, 2000).

## Background

- [Blum–Feldman–Micali and Feige–Lapidot–Shamir theorem: NIZK proofs for all of NP in the CRS model](../../signatures-and-protocols/zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/bfm-fls-nizk-for-np.md)
- [Trapdoor permutations](../hardness-assumptions/trapdoor-permutations.md)

## Sources

- M. Naor and M. Yung, "Public-key cryptosystems provably secure against chosen ciphertext attacks", *Proceedings of the 22nd Annual ACM Symposium on Theory of Computing (STOC 1990)*, 427–437.
- A. Sahai, "Non-malleable non-interactive zero knowledge and adaptive chosen-ciphertext security", *Proceedings of the 40th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1999)*, 543–553.
- D. Dolev, C. Dwork, and M. Naor, "Nonmalleable cryptography", *SIAM Journal on Computing* 30(2) (2000), 391–437 (conference version: *STOC 1991*, 542–552).
- O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University Press, 2004, Section 5.4.4.
