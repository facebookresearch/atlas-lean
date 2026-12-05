# IND-CPA security of acyclic BGV and BFV key-switching chains

Generating distinct Ring-LWE secret keys across multiplicative levels $L, L-1, \dots, 0$ makes BGV and BFV key-switching hints acyclic, proving leveled IND-CPA security from standard Ring-LWE without circular security.

Let $L \ge 1$ be a multiplicative depth bound, and let $R_q = \mathbb{Z}_q[X]/(X^n + 1)$ for power-of-two $n \ge 1$ and modulus chain $q_L > \dots > q_0$. Sample $L + 1$ independent Ring-LWE secret keys $s_L, s_{L-1}, \dots, s_0$ from the secret distribution $\chi_s$. For each level $j \in \{1, \dots, L\}$, publish the gadget key-switching hint $\mathrm{evk}_{j \to j-1}$ encrypting the radix-$T$ scaled components of $s_j^2$ (and any needed Galois automorphisms $\tau_k(s_j)$) under the *next* level's independent secret key $s_{j-1}$ using Ring-LWE encryptions with noise distribution $\chi_e$.

**Theorem (Brakerski–Gentry–Vaikuntanathan; Brakerski).** If Ring-LWE is hard for the parameters $(n, q_j, \chi_s, \chi_e)$ at every level $0 \le j \le L$, then the leveled BGV (respectively BFV) scheme with public evaluation keys $\{\mathrm{evk}_{j \to j-1}\}_{j=1}^L$ is IND-CPA secure with no circular-security assumption, with total distinguishing advantage bounded by $(L + 2)$ times the maximum per-level Ring-LWE advantage (accounting for the $L$ evaluation-key levels, the level-$L$ public key, and the challenge ciphertext).

## Proof sketch

Proceed by a backward hybrid argument over levels $j = 0, 1, \dots, L$. At step $j = 0$, $s_0$ is never encrypted under any key, so $\mathrm{evk}_{1 \to 0}$ is indistinguishable from uniform under Ring-LWE with secret $s_0$. Inductively at step $j \ge 1$, the encryption of $s_j$ under $s_{j-1}$ was already replaced by uniform at step $j - 1$, so $s_j$ is independent of all previously modified keys and $\mathrm{evk}_{j+1 \to j}$ (or the level-$L$ public key at $j = L$) is replaced by uniform via Ring-LWE with secret $s_j$. One final Ring-LWE step replaces the challenge ciphertext under the uniform level-$L$ public key by uniform, hiding the challenge bit completely ($L + 2$ Ring-LWE hops in total).

## Depends on

- [BGV and BFV ring ciphertexts](bgv-bfv-ciphertexts.md)
- [Relinearization by gadget key switching](relinearization.md)
- [Security of an acyclic encrypted-key chain](../bootstrapping-constructions/key-chain-security.md)
- [Decision Module-LWE](../../lattice-and-code-based-cryptography/lattice-problems/decision-module-lwe.md)

## Proof depends on

- [BGV and BFV ring ciphertexts](bgv-bfv-ciphertexts.md)
- [Relinearization by gadget key switching](relinearization.md)
- [Security of an acyclic encrypted-key chain](../bootstrapping-constructions/key-chain-security.md)
- [Decision Module-LWE](../../lattice-and-code-based-cryptography/lattice-problems/decision-module-lwe.md)
- [Hybrid argument](../../../security-games/games-and-advantages/advantage-le-sum.md)

## Sources

- Z. Brakerski, C. Gentry, and V. Vaikuntanathan, "(Leveled) Fully Homomorphic Encryption without Bootstrapping", *ACM Transactions on Computation Theory* 6(3), 2014, Section 4.2 ([DOI 10.1145/2633600](https://doi.org/10.1145/2633600)).
- Z. Brakerski, "Fully Homomorphic Encryption without Modulus Switching from Classical GapSVP", *CRYPTO 2012*, LNCS 7417, Section 4 ([DOI 10.1007/978-3-642-32009-5_50](https://doi.org/10.1007/978-3-642-32009-5_50)).
