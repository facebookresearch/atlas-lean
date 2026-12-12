# Threshold fully homomorphic encryption (ThFHE)

A $t$-out-of-$N$ threshold fully homomorphic encryption (ThFHE) scheme distributes the FHE secret key into shares $(\mathrm{sk}_1, \dots, \mathrm{sk}_N)$ under a single joint public key $\mathrm{pk}$, allowing homomorphic evaluation on a single ciphertext space and decryption only when at least $t$ parties contribute partial decryptions.

Let $1 \le t \le N$ be integers (the reconstruction threshold and total number of parties). A **$t$-out-of-$N$ threshold fully homomorphic encryption (ThFHE)** scheme consists of five algorithms $(\mathsf{Setup}, \mathsf{Enc}, \mathsf{Eval}, \mathsf{PartDec}, \mathsf{FinDec})$:

1. $\mathsf{Setup}(1^\lambda, 1^L, t, N) \to (\mathrm{pk}, \mathrm{sk}_1, \dots, \mathrm{sk}_N)$: produces a single joint public key $\mathrm{pk}$ and $N$ secret key shares (via a trusted dealer or a distributed key generation protocol such as additive or Shamir sharing of the LWE secret $s$).
2. $\mathsf{Enc}(\mathrm{pk}, m) \to c$ and $\mathsf{Eval}(\mathrm{pk}, C, c_1, \dots, c_k) \to \hat{c}$: standard single-key FHE encryption and evaluation, so ciphertext size does not grow with $N$.
3. $\mathsf{PartDec}(\mathrm{sk}_i, \hat{c}) \to p_i$: party $i$ computes a partial decryption share of $\hat{c}$ (typically incorporating fresh flooding noise to hide $\mathrm{sk}_i$ and the evaluation noise).
4. $\mathsf{FinDec}(\{p_i\}_{i \in S}, \hat{c}) \to y$: combines partial decryption shares from any qualified subset $S \subseteq \{1, \dots, N\}$ of size $|S| \ge t$ to recover $C(m_1, \dots, m_k)$.

Security requires both **semantic security** against any coalition $T$ of size $|T| < t$ and **simulation-based partial-decryption security** (any coalition of size $< t$ observing partial decryptions of evaluated ciphertexts learns nothing beyond the decrypted output $C(m_1, \dots, m_k)$).

## Depends on

- [Bootstrapping gives leveled fully homomorphic encryption](../../public-key/homomorphic-encryption/bootstrapping-constructions/leveled-fhe-from-bootstrapping.md)

## Proof depends on

None.

## Sources

- G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, "Multiparty computation with low communication, computation and interaction via threshold FHE", in *EUROCRYPT 2012*, Lecture Notes in Computer Science 7237, Springer, 2012, pp. 483–501, [doi:10.1007/978-3-642-29011-4_29](https://doi.org/10.1007/978-3-662-29011-4_29).
- D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai, "Threshold cryptosystems from threshold fully homomorphic encryption", in *CRYPTO 2018*, Lecture Notes in Computer Science 10991, Springer, 2018, pp. 565–596, [doi:10.1007/978-3-319-96884-1_19](https://doi.org/10.1007/978-3-319-96884-1_19), Definition 3.1.
