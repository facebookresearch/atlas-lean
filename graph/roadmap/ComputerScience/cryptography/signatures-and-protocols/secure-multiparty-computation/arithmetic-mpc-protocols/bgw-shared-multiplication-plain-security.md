# Plain-model realization of BGW shared multiplication

Let $\mathbb F$ contain at least $n$ distinct nonzero evaluation points and let
$t<n/3$.  There exists a plain-model protocol that perfectly securely realizes
the malicious shared-multiplication functionality against every static
malicious adversary corrupting at most $t$ parties.

## Depends on

- [Perfect security against static malicious adversaries](../perfect-malicious-security.md)
- [Perfect security of BGW shared multiplication](bgw-shared-multiplication-security.md)

## Proof depends on

- [Sequential modular composition for corruption-aware perfect security](../sequential-modular-composition.md)
- [Perfect security of bivariate BGW verifiable secret sharing](bgw-bivariate-vss-security.md)
- [Perfect security of corruption-aware matrix multiplication](bgw-corruption-aware-matrix-multiplication-security.md)
- [Perfect security of verifiably sharing shares](bgw-subshare-vss-security.md)
- [Perfectly secure evaluation of a shared polynomial](bgw-shared-polynomial-evaluation-security.md)
- [Perfect security of BGW verified product sharing](bgw-verified-product-sharing-security.md)
- [Perfect security of BGW shared multiplication](bgw-shared-multiplication-security.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §6.7, Corollary 6.19 and its proof, p. 140 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
