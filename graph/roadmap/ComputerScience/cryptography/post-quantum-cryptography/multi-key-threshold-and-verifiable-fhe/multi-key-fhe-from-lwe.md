# Construction of multi-key FHE from standard LWE via ciphertext extension

Under the standard Learning With Errors (LWE) assumption with subexponential modulus-to-noise ratio, there exists a leveled multi-key FHE scheme with a one-round distributed decryption protocol, constructed by extending single-key GSW ciphertexts to block matrices under concatenated secret keys.

Assume the hardness of the Learning With Errors (LWE) problem with parameters $(n, q, \chi)$ supporting leveled GSW homomorphic encryption of depth $L$ (modulus-to-noise ratio $q/B = 2^{\operatorname{poly}(\lambda, L)}$).

In the **Clear–McGoldrick / Mukherjee–Wichs** LWE-based multi-key FHE construction:

1. **Shared CRS and independent keys:** All parties share a common random matrix $B \in \mathbb{Z}_q^{(n-1) \times m}$ in the CRS; party $i$ samples a short secret $s_i \in \mathbb{Z}_q^{n-1}$ and error $e_i$, sets $b_i = s_i B + e_i \pmod{q}$, and publishes $\mathrm{pk}_i = b_i$ with secret key $t_i = (-s_i, 1) \in \mathbb{Z}_q^n$.
2. **Ciphertext extension:** Using a **masking scheme** attached to each fresh GSW ciphertext $C \in \mathbb{Z}_q^{n \times m}$ under $\mathrm{pk}_i$, any party can publicly expand $C$ to a block matrix $\widehat{C} \in \mathbb{Z}_q^{Kn \times Km}$ (putting $C$ on each diagonal block and deterministic LWE-masking helper matrices $X_j$ in row $i$, column $j$) satisfying the multi-key GSW invariant

$$
(t_1, \dots, t_K)\, \widehat{C} \approx \mu \cdot (t_1, \dots, t_K)\, \widehat{G} \pmod{q},
$$

where $\widehat{G} = I_K \otimes G$ is the expanded gadget matrix.
3. **Homomorphic evaluation and one-round threshold decryption:** Extended ciphertexts support standard GSW matrix addition and multiplication across all $K$ keys, and noise-flooded partial decryptions allow a two-round semi-honest multiparty computation protocol for arbitrary polynomial-size circuits from LWE alone.

## Depends on

- [Multi-key fully homomorphic encryption (MKFHE)](multi-key-fully-homomorphic-encryption.md)
- [Integer smudging lemma for FHE circuit privacy](../../public-key/homomorphic-encryption/bootstrapping-constructions/smudging-lemma-fhe-circuit-privacy.md)

## Proof depends on

- [Multi-key fully homomorphic encryption (MKFHE)](multi-key-fully-homomorphic-encryption.md)
- [Integer smudging lemma for FHE circuit privacy](../../public-key/homomorphic-encryption/bootstrapping-constructions/smudging-lemma-fhe-circuit-privacy.md)

## Expansion

Break down into: (1) GSW encryption under shared-matrix CRS and masking helper ciphertexts encrypting the randomness matrix $R$; (2) correctness and noise-growth bound of the $K$-key block-matrix expansion $\widehat{C}$; (3) IND-CPA security reduction to LWE for the masked ciphertext; (4) simulation security of one-round distributed decryption via smudging noise.

## Sources

- M. Clear and C. McGoldrick, "Multi-identity and multi-key leveled FHE from learning with errors", in *CRYPTO 2015*, Lecture Notes in Computer Science 9216, Springer, 2015, pp. 630–656, [doi:10.1007/978-3-662-48000-7_31](https://doi.org/10.1007/978-3-662-48000-7_31).
- P. Mukherjee and D. Wichs, "Two round multiparty computation via multi-key FHE", in *EUROCRYPT 2016*, Lecture Notes in Computer Science 9666, Springer, 2016, pp. 735–763, [doi:10.1007/978-3-662-49896-5_26](https://doi.org/10.1007/978-3-662-49896-5_26), Theorem 4.1 and Theorem 5.1.
