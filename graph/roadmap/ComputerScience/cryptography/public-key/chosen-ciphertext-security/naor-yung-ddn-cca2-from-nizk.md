# Naor–Yung and Dolev–Dwork–Naor theorem: generic IND-CCA encryption from IND-CPA and NIZK

Chosen-ciphertext security (both non-adaptive IND-CCA1 and adaptive IND-CCA2 / non-malleability) can be constructed generically in the standard model from any IND-CPA public-key encryption scheme combined with Non-Interactive Zero-Knowledge proofs.

**Theorem (Naor and Yung, 1990; Dolev, Dwork, and Naor, 2000; Sahai, 1999).**

1. (**Naor–Yung IND-CCA1**) Given any IND-CPA public-key encryption scheme and any NIZK proof system for $\mathsf{NP}$, the double-encryption paradigm—publishing two independent public keys $(pk_1, pk_2)$ and a CRS $\sigma$, encrypting $m$ as $(E_{pk_1}(m; r_1), E_{pk_2}(m; r_2), \pi)$ where $\pi$ is a NIZK proof that both ciphertexts encrypt the same plaintext—is IND-CCA1 secure.
2. (**DDN / Sahai IND-CCA2**) Using a one-time strongly unforgeable signature scheme (signing the double ciphertext with a fresh verification key $vk$) together with a simulation-sound NIZK proof (or DDN's many-key selector construction), one obtains a generic IND-CCA2 secure (and non-malleable) public-key encryption scheme from enhanced trapdoor permutations.

## Depends on

- [Chosen-ciphertext security implies chosen-plaintext security](public-key-encryption-notions-and-relations/cca-implies-cpa.md)
- [Blum–Feldman–Micali and Feige–Lapidot–Shamir theorem: NIZK proofs for all of NP in the CRS model](../../signatures-and-protocols/zero-knowledge-and-arguments/bfm-fls-nizk-for-np.md)
- [Data of a key-indexed trapdoor family](../hardness-assumptions/family.md)

## Proof depends on

- [Chosen-ciphertext security implies chosen-plaintext security](public-key-encryption-notions-and-relations/cca-implies-cpa.md)
- [Blum–Feldman–Micali and Feige–Lapidot–Shamir theorem: NIZK proofs for all of NP in the CRS model](../../signatures-and-protocols/zero-knowledge-and-arguments/bfm-fls-nizk-for-np.md)

## Expansion

Formalize IND-CCA1, IND-CCA2, and simulation-sound NIZK proofs. Prove the Naor–Yung / Sahai reduction via hybrid games: (1) replace the real CRS and challenge proof $\pi^*$ with a simulated CRS and simulated proof (indistinguishable by NIZK zero knowledge); (2) switch the decryption oracle from using $sk_1$ to using $sk_2$ (identical behavior on all valid ciphertexts except with negligible probability, by NIZK soundness / simulation soundness); (3) replace the first component $E_{pk_1}(m_b; r_1)$ in the challenge ciphertext by $E_{pk_1}(0; r_1)$ using IND-CPA security of $pk_1$ while answering decryption queries using $sk_2$; and (4) switch decryption back to $sk_1$ and replace $E_{pk_2}(m_b; r_2)$ using IND-CPA security of $pk_2$.

## Sources

- M. Naor and M. Yung, "Public-key cryptosystems provably secure against chosen ciphertext attacks", *Proceedings of the 22nd Annual ACM Symposium on Theory of Computing (STOC 1990)*, 427–437.
- D. Dolev, C. Dwork, and M. Naor, "Nonmalleable cryptography", *SIAM Journal on Computing* 30(2) (2000), 391–437 (conference version: *STOC 1991*, 542–552).
- A. Sahai, "Non-malleable non-interactive zero knowledge and adaptive chosen-ciphertext security", *Proceedings of the 40th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1999)*, 543–553.
