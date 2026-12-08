# Security of leveled BGV and of Brakerski's scale-invariant scheme from acyclic key chains

Generating a fresh secret key for each multiplicative level makes the key-switching hints of the leveled BGV scheme and of Brakerski's scale-invariant scheme acyclic, so the security of each follows from its basic assumption by a hybrid argument, without a circular-security assumption.

1. (*BGV*; Brakerski–Gentry–Vaikuntanathan, full version, §§3.1 and 4.5.) Let $E$ be the basic BGV encryption scheme, semantically secure under the General Learning with Errors assumption $\mathrm{GLWE}_{n,f,q,\chi}$ (which covers LWE, with $d = 1$, and Ring-LWE, with $n = 1$). In the leveled scheme, each level $j$ has its own secret key $s_j$, and the key-switching hint for level $j$ encrypts a function of $s_j$ under $s_{j-1}$. Since this chain of encrypted secret keys is acyclic, the semantic security of the leveled scheme follows from the semantic security of $E$ by a standard hybrid argument.
2. (*Brakerski*; full version, Lemma 4.1.) Let $n, q, \chi$ be parameters for which the decision-LWE assumption $\mathrm{DLWE}_{n,q,\chi}$ holds, and let $L = L(n)$ be polynomially bounded. For the scale-invariant scheme $\mathsf{SI\text{-}HE}$ over $\mathbb{Z}_q$, for every $m \in \{0, 1\}$, if $(pk, evk, sk) \leftarrow \mathsf{SI\text{-}HE.Keygen}(1^L, 1^n)$ and $c \leftarrow \mathsf{SI\text{-}HE.Enc}_{pk}(m)$, the joint distribution $(pk, evk, c)$ is computationally indistinguishable from uniform.

## Proof sketch

In Brakerski's proof, write $(pk, evk, c) = (P_0, P_{0:1}, \dots, P_{L-1:L}, c)$. The last hint $P_{L-1:L}$ is the only use of $s_L$, so it is indistinguishable from uniform under DLWE. The hints $P_{i-1:i}$ are replaced by uniform in descending order by the same argument, leaving $(P_0, c)$, a public key and ciphertext of Regev's scheme, which is indistinguishable from uniform under DLWE. BGV's argument is the same hybrid over its acyclic key chain.

## Depends on

- [BGV and BFV ring ciphertexts](bgv-bfv-ciphertexts.md)
- [Security of an acyclic encrypted-key chain](../bootstrapping-constructions/key-chain-security.md)
- [Decision Module-LWE](../../lattice-and-code-based-cryptography/lattice-problems/decision-module-lwe.md)

## Proof depends on

- [BGV and BFV ring ciphertexts](bgv-bfv-ciphertexts.md)
- [Security of an acyclic encrypted-key chain](../bootstrapping-constructions/key-chain-security.md)
- [Decision Module-LWE](../../lattice-and-code-based-cryptography/lattice-problems/decision-module-lwe.md)
- [Hybrid argument](../../../security-games-and-reductions/games-and-advantages/advantage-le-sum.md)

## Sources

- Z. Brakerski, C. Gentry, and V. Vaikuntanathan, "(Leveled) Fully Homomorphic Encryption without Bootstrapping", *ACM Transactions on Computation Theory* 6(3), 2014 ([DOI 10.1145/2633600](https://doi.org/10.1145/2633600)); full version, IACR ePrint 2011/277, Sections 2.3, 3.1 and 4.5.
- Z. Brakerski, "Fully Homomorphic Encryption without Modulus Switching from Classical GapSVP", *CRYPTO 2012*, LNCS 7417 ([DOI 10.1007/978-3-642-32009-5_50](https://doi.org/10.1007/978-3-642-32009-5_50)); full version, IACR ePrint 2012/078, Section 4, Lemma 4.1.
