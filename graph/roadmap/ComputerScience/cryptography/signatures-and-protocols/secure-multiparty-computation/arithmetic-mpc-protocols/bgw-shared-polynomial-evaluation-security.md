# Perfectly secure evaluation of a shared polynomial

Let $\mathbb F$ be a finite field with distinct nonzero points
$\alpha_1,\ldots,\alpha_n$, and let $0\le t<n/3$.  Suppose the honest
parties' inputs are evaluations $f(\alpha_i)$ of one polynomial
$f\in\mathbb F[X]$ of degree at most $t$.  For a fixed public index $k$,
Functionality 6.10 gives each party $P_i$ the pair
$(f(\alpha_i),f(\alpha_k))$.

Protocol 6.11 perfectly securely realizes this functionality against static
malicious adversaries in the hybrid model for verifiably sharing shares.  It
computes $f(\alpha_k)$ as a public linear combination of the shared inputs and
uses Reed–Solomon decoding for robust reconstruction.

## Depends on

- [Perfect security against static malicious adversaries](../perfect-malicious-security.md)
- [Perfect security of verifiably sharing shares](bgw-subshare-vss-security.md)

## Proof depends on

- [Perfect security of corruption-aware matrix multiplication](bgw-corruption-aware-matrix-multiplication-security.md)
- [Robust Shamir reconstruction against malicious parties via Reed–Solomon decoding](bgw-malicious-reed-solomon-reconstruction.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §6.5, Functionality 6.10, Protocol 6.11 and Theorem 6.12, pp. 116–121 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
