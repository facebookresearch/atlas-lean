# IND-CCA2 security of Classic McEliece in the ROM and QROM

Classic McEliece KEM achieves IND-CCA2 security in both the classical and quantum random oracle models under the Goppa code indistinguishability and binary syndrome decoding assumptions.

Consider the Classic McEliece KEM with parameters $(m, n, t, \ell)$ where the underlying deterministic systematic Niederreiter map $e \mapsto [I_{mt} \mid T] e^{\mathsf T}$ is perfectly correct ($\delta = 0$) and injective on weight-$t$ vectors $W_{n, t}$, with $H$ modeled as a random oracle (classical or quantum). For every IND-CCA2 adversary $\mathcal{A}$ making at most $q_H$ random-oracle queries and $q_D$ decapsulation queries:

1. In the classical ROM, $\mathrm{Adv}^{\mathrm{IND\text{-}CCA2}}(\mathcal{A})$ is tightly bounded by the Goppa code indistinguishability advantage plus the OW-CPA advantage against random binary syndrome decoding $\mathrm{SD}(n, n - mt, t)$, up to a negligible term in $q_H / |W_{n, t}|$.
2. In the QROM, the implicit-rejection KEM transform over a deterministic, perfectly correct PKE achieves IND-CCA2 security from either (a) disjoint simulatability (DS) tightly in the style of Saito–Xagawa–Yamakawa (2018), or (b) OW-CPA of random binary syndrome decoding with a quadratic $q_H$-dependent security loss (Bindel–Hamburg–Hövelmanns–Hülsing–Persichetti, 2019), plus the Goppa code indistinguishability advantage.

## Expansion

The proof route: replace the systematic Goppa public key $T$ by a uniformly random matrix of the same dimensions via Goppa code indistinguishability. Because the deterministic Niederreiter encryption map is perfectly correct and injective on $W_{n, t}$, apply the implicit-rejection Fujisaki–Okamoto security theorem in the ROM (Hofheinz–Hövelmanns–Kiltz) and the QROM implicit-rejection KEM theorems for deterministic perfectly correct PKE (Bindel et al. from OW-CPA, or Saito–Xagawa–Yamakawa from disjoint simulatability).

The injectivity on $W_{n, t}$ has a page: [syndromes of low-weight vectors are distinct](syndromes-of-low-weight-vectors-are-distinct.md). It remains to split into: (2) the ROM tight reduction from Classic McEliece IND-CCA2 to Goppa indistinguishability and $\mathrm{SD}(n, n - mt, t)$ via the implicit-rejection FO bound; and (3) the QROM reductions via Bindel et al.'s OW-CPA implicit-rejection theorem and Saito–Xagawa–Yamakawa's tight disjoint-simulatability theorem.

## Depends on

- [Classic McEliece key encapsulation mechanism](classic-mceliece-kem.md)
- [Binary syndrome decoding and Goppa code indistinguishability](syndrome-decoding-problem.md)
- [IND-CCA security of $\mathrm{FO}^{\not\perp}$ in the random oracle model](../../../chosen-ciphertext-security/fujisaki-okamoto-kem-transforms/fo-implicit-rejection-ind-cca.md)
- [The quantum random oracle model](../../../../security-games/quantum-random-oracle-techniques/quantum-random-oracle-model.md)

## Proof depends on

- [Classic McEliece key encapsulation mechanism](classic-mceliece-kem.md)
- [Minimum distance of separable binary Goppa codes](binary-goppa-minimum-distance.md)
- [Syndromes of low-weight vectors are distinct](syndromes-of-low-weight-vectors-are-distinct.md), for the injectivity of the encryption map on $W_{n, t}$
- [Binary syndrome decoding and Goppa code indistinguishability](syndrome-decoding-problem.md)
- [IND-CCA security of $\mathrm{FO}^{\not\perp}$ in the random oracle model](../../../chosen-ciphertext-security/fujisaki-okamoto-kem-transforms/fo-implicit-rejection-ind-cca.md)
- [The quantum random oracle model](../../../../security-games/quantum-random-oracle-techniques/quantum-random-oracle-model.md)

## Sources

- D. Hofheinz, K. Hövelmanns, and E. Kiltz, "A Modular Analysis of the Fujisaki–Okamoto Transformation", *TCC 2017*, LNCS 10677, Theorem 3.4 ([DOI 10.1007/978-3-319-70500-2_12](https://doi.org/10.1007/978-3-319-70500-2_12)).
- T. Saito, K. Xagawa, and T. Yamakawa, "Tightly-Secure Key-Encapsulation Mechanism in the Quantum Random Oracle Model", *EUROCRYPT 2018*, LNCS 10822, Theorem 4.2 ([DOI 10.1007/978-3-319-78372-7_17](https://doi.org/10.1007/978-3-319-78372-7_17)).
- N. Bindel, M. Hamburg, K. Hövelmanns, A. Hülsing, and E. Persichetti, "Tighter Proofs of CCA Security in the Quantum Random Oracle Model", *TCC 2019*, LNCS 11892 ([DOI 10.1007/978-3-030-36033-7_3](https://doi.org/10.1007/978-3-030-36033-7_3)).
- D. J. Bernstein et al., *Classic McEliece: Conservative Code-Based Cryptography — Cryptosystem Specification*, 23 October 2022 ([classic.mceliece.org](https://classic.mceliece.org/mceliece-spec-20221023.pdf)).
