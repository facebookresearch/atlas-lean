# Simulation security of threshold FHE partial decryption via noise flooding

In an LWE/RLWE threshold FHE scheme where an evaluated ciphertext has error bounded by $B_{\mathrm{eval}}$, adding independent smudging noise of bound $B_{\mathrm{smudge}} \ge 2^{\lambda} B_{\mathrm{eval}}$ to each honest party's partial decryption makes the partial decryptions statistically simulatable from the plaintext output alone.

Consider an $N$-of-$N$ (or $t$-of-$N$ linear secret-shared) LWE/RLWE threshold FHE scheme over modulus $q$ where the secret key $s = \sum_{i=1}^N s_i$ is additively shared (or Shamir-shared with Lagrange coefficients cleared by $(N!)^2$), and an evaluated ciphertext $\hat{c} = (c_0, c_1)$ satisfies the linear decryption relation

$$
c_0 - \langle c_1, s \rangle = \Delta \cdot \mu + e_{\mathrm{eval}} \pmod{q}, \qquad \|e_{\mathrm{eval}}\|_\infty \le B_{\mathrm{eval}}.
$$

Each party $i$ computes its partial decryption share as $p_i = \langle c_1, s_i \rangle + e_i^{\mathrm{sm}} \pmod{q}$, where $e_i^{\mathrm{sm}}$ is sampled uniformly from $[-B_{\mathrm{smudge}}, B_{\mathrm{smudge}}]$ (or from a discrete Gaussian of width $\sigma_{\mathrm{smudge}}$).

Suppose the parameters satisfy the **noise-flooding (smudging) condition** and the **decryption correctness bound**:

$$
B_{\mathrm{smudge}} \ge 2^\lambda \cdot B_{\mathrm{eval}}, \qquad B_{\mathrm{eval}} + N \cdot B_{\mathrm{smudge}} < \frac{\Delta}{2}.
$$

Then:
1. **Correctness:** $\mathsf{FinDec}$ rounds $c_0 - \sum_{i=1}^N p_i = \Delta \cdot \mu + (e_{\mathrm{eval}} - \sum_i e_i^{\mathrm{sm}})$ to $\mu$ with probability $1$.
2. **Statistical simulation security:** For any static corruption of $N - 1$ parties (say all $i \neq h$), there exists a PPT simulator $\mathsf{Sim}$ that, given only the corrupted shares $\{s_i\}_{i \neq h}$, $\hat{c}$, and the decrypted message $\mu$ (without $s_h$ or $e_{\mathrm{eval}}$), outputs a simulated honest partial decryption $\tilde{p}_h = c_0 - \Delta \cdot \mu - \sum_{i \neq h} \langle c_1, s_i \rangle + \tilde{e}_h^{\mathrm{sm}}$ whose statistical distance from the real $p_h$ is at most $2^{-\lambda}$ (up to a small polynomial factor in the ring dimension).

## Depends on

- [Threshold fully homomorphic encryption (ThFHE)](threshold-fully-homomorphic-encryption.md)
- [Integer smudging lemma for FHE circuit privacy](../../public-key/homomorphic-encryption/bootstrapping-constructions/smudging-lemma-fhe-circuit-privacy.md)

## Proof depends on

- [Threshold fully homomorphic encryption (ThFHE)](threshold-fully-homomorphic-encryption.md)
- [Integer smudging lemma for FHE circuit privacy](../../public-key/homomorphic-encryption/bootstrapping-constructions/smudging-lemma-fhe-circuit-privacy.md)

## Expansion

Break down into: (1) exact identity $p_h = c_0 - \Delta\mu - \sum_{i \neq h}\langle c_1, s_i\rangle - e_{\mathrm{eval}} + e_h^{\mathrm{sm}}$; (2) application of the integer smudging lemma showing $\mathrm{SD}(e_h^{\mathrm{sm}} - e_{\mathrm{eval}},\, \tilde{e}_h^{\mathrm{sm}}) \le B_{\mathrm{eval}} / (2 B_{\mathrm{smudge}} + 1) \le 2^{-\lambda}$ per coordinate; (3) extension from $N$-of-$N$ additive sharing to $t$-of-$N$ Shamir sharing via clearing Lagrange denominators by $(N!)^2$.

## Sources

- G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, "Multiparty computation with low communication, computation and interaction via threshold FHE", in *EUROCRYPT 2012*, LNCS 7237, Springer, 2012, pp. 483–501, [doi:10.1007/978-3-642-29011-4_29](https://doi.org/10.1007/978-3-642-29011-4_29), Lemma 2.1 and Section 3.
- D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai, "Threshold cryptosystems from threshold fully homomorphic encryption", in *CRYPTO 2018*, LNCS 10991, Springer, 2018, pp. 565–596, [doi:10.1007/978-3-319-96884-1_19](https://doi.org/10.1007/978-3-319-96884-1_19), Theorem 4.2.
