# Arithmetic MPC: BGW, Beaver Triples and SPDZ

- [Beaver's multiplication with dealer triples is correct and perfectly private](beaver-multiplication-triples.md)
- [Verifying product relations between additive shares](product-relation-verification-protocol.md)
- [Additive attacks on Beaver-triple openings](beaver-additive-attack.md)
- [SPDZ authenticated secret sharing](spdz-authenticated-sharing.md)
- [Simulation privacy of product-relation verification](product-relation-privacy.md)
- [Soundness of product-relation verification against a corrupt dealer](product-relation-soundness.md)
- [BGW degree reduction and gate privacy](bgw-degree-reduction.md)
- [Soundness of the SPDZ batch MAC check](spdz-maccheck-soundness.md)
- [Robust Shamir reconstruction against malicious parties via Reed–Solomon decoding](bgw-malicious-reed-solomon-reconstruction.md)
- [Bivariate-polynomial tools for BGW verifiable secret sharing](bgw-bivariate-polynomial-tools.md)
- [Perfect security of bivariate BGW verifiable secret sharing](bgw-bivariate-vss-security.md)
- [Perfect security of corruption-aware matrix multiplication](bgw-corruption-aware-matrix-multiplication-security.md)
- [Perfect security of verifiably sharing shares](bgw-subshare-vss-security.md)
- [Perfectly secure evaluation of a shared polynomial](bgw-shared-polynomial-evaluation-security.md)
- [Perfect security of BGW verified product sharing](bgw-verified-product-sharing-security.md)
- [Perfect security of BGW shared multiplication](bgw-shared-multiplication-security.md)
- [Plain-model realization of BGW shared multiplication](bgw-shared-multiplication-plain-security.md)
- [Perfect active security of BGW circuit evaluation for t < n/3](bgw-malicious-circuit-security.md)
- [Perfect active security of the BGW protocol for t < n/3](bgw-malicious-plain-security.md)

## Threshold context

Asharov and Lindell explain that the malicious perfect-security threshold
$t<n/3$ follows from the corresponding Byzantine-agreement threshold, while
information-theoretic *statistical* security with broadcast is possible for
$t<n/2$ (§1.2, p. 61).  Ben-Or, Goldwasser and Wigderson prove that some
functions have no $n/3$-resilient protocol, even when broadcast is available
(Theorem 4 and its proof).

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §1.2, p. 61 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
- Michael Ben-Or, Shafi Goldwasser and Avi Wigderson, "Completeness theorems for non-cryptographic fault-tolerant distributed computation", *STOC 1988*, Theorem 4 and its proof ([DOI 10.1145/62212.62213](https://doi.org/10.1145/62212.62213)).
